# Simulator model for participants

This page describes the engine behavior used by the challenge wrapper. The
[scored profile](../profiles/dev/profile.json) and
[performance specification](../docs/performance-evaluation.md) fix its numerical
parameters. The [configuration reference](src/configuration/reference.json)
describes engine keys and defaults. Participants optimize their protocol within
these frozen rules; they do not change the model or recognize generated cases.

## Node steps and the interface

Each node has a state, one processing queue, and an inbox. Functionality callbacks
have their own FIFO and are processed before ordinary messages and inputs; those
share an arrival-order FIFO. A step handles one inbox item and then performs one
poll cycle. With no item, it performs a bare poll. A node processes one step at a
time. Self-delivery is an ordinary message in the inbox.

The [17-function ABI](src/src/protocol_layer/driver/sim_abi.h) covers session and
state creation, proposal/validation inputs, message delivery, a local random step,
message output, ASKS/CRH requests and callbacks, and return handling. The fixed
poll order is:

1. Take one local random step.
2. Collect outgoing protocol messages.
3. Collect ASKS activation, dealing, reconstruction, and evaluation requests.
4. Collect CRH requests.
5. Check for a first return and mark it returned.

The engine holds a step's outputs until its modeled processing cost has elapsed.
Only then do sends, requests, and commits take effect. A returned node continues
processing because other nodes may still need its messages. Crashing a node drops
its queued inputs and the outputs of any unfinished step.

See [node.c](src/src/simulator_core/node_runtime/node.c) and
[driver.c](src/src/protocol_layer/driver/driver.c) for the fixed ordering, and the
[adapter](adapter/README.md) for parameter and random-distribution restrictions.

## Communication and packet sizes

The scored network has constant one-way propagation delay and one shared FIFO
uplink and downlink per node. A broadcast sends one charged copy to every other
node; self-delivery does not use a network link. Different nodes' queues, and a
node's uplink and downlink, are independent. Functionality datagrams use the same
network resources as protocol traffic.

For a datagram of `wire` bytes and bandwidth `bps`, transmission takes
`floor(wire * 8 * 10^9 / bps)` nanoseconds. A send starts after the sender's
previous queued transmission finishes, then pays transmission plus propagation.
The receiver queues the arrival behind its downlink traffic and pays downlink
transmission. Rounding occurs per transmission. In engine configurations,
bandwidth zero means unlimited; the scored profile uses 100 Mbit/s both ways.

The profile adds a 5-byte datagram header and 66-byte packet headers. A datagram
starts a packet unless that connection already has two packets waiting and the
last has room; then it joins that packet. Packet payload capacity is 1,448 bytes;
larger datagrams pay the corresponding number of headers. The receiver pays for
the same wire bytes as the sender. These are fixed modeling choices, not a full
transport-stack implementation. The constant network model adds no random loss
or duplication; scenario and adversary rules govern delayed or withheld delivery.

See [network.c](src/src/resource_models/network/network.c) and
[size.c](src/src/resource_models/size/size.c). The workload's dissemination of
validation votes is separate: it schedules input delivery without charging network
bandwidth, as stated in the [performance specification](../docs/performance-evaluation.md#workload-and-fault-model).

## Computation and resource accounting

The scored table model charges each step:

```text
base(step kind) + sum(request count × request cost) + output count × c_out
```

Proposals, valid votes, and delivered messages use `c_msg`; functionality callbacks
and bare polls use `c_poll`. The MVP fixes these to 40 and 20 microseconds, with
`c_out = 0`, CRH/ASKS evaluation at 0.5 microseconds, and ASKS sharing/reconstruction
at 50 microseconds. ASKS activation has no additional table charge. Faulty nodes'
executed steps use the same table. Arbitrary computation inside a handler is not
instruction-metered; host callback and stage budgets remain separate limits.

The resource ledger counts delivered wire bytes, with a 256 MiB limit per node.
The engine field `retained_bytes` does not measure complete retained protocol
state, inbox buffers, or peak heap use. The 10,000 ns initialization charge is
provisional. See [compute.c](src/src/resource_models/compute/compute.c) and the
[full cost table](../docs/performance-evaluation.md#costs-and-resources).

## Ideal functionality service

An ASKS deal is identified by dealer and byte-string tag. Dealing requires the
dealer's activation. The scored service models three sharing rounds, with
quorum-driven messages; a node learns a deal after sharing and its activation.
Reconstruction requires that node to have activated and learned the deal, and
sends reconstruction traffic to all nodes. A reconstruction request becomes
effective after reaching every non-faulty node; `f + 1` effective requests reveal
the deal. Evaluation requires that node's reconstruction request and is answered
when the deal is revealed. Sharing and reconstruction datagrams each use the
profile's 64-byte setting, in addition to network framing.

CRH requests return SHA-256 digests. ASKS values are derived deterministically from
the functionality stream and deal/data identifiers, using unbiased range sampling.
Repeated permitted requests give consistent results. Preconditions, repeats, and
callback timing are implemented in the [functionality servers](src/src/resource_models/functionality/).

The simulator exercises only a subset of the formal primitive/adversary semantics.
Its faulty nodes do not submit arbitrary chosen-value ASKS tables or unrestricted
Byzantine reconstruction calls, and its hash service does not exercise finite-table
exhaustion. Candidate proofs must still respect the broader frozen
[cryptographic model](../docs/cryptographic-model.md). Simulated sampling and service
code are trusted implementations, without a proved refinement to those ideal
semantics or a concrete cryptographic security claim.
