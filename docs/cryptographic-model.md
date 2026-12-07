# Cryptographic model

The imported specifications in `Consensus/Crypto/SecretSharing.lean` and
`Consensus/Crypto/CRH.lean` are authoritative for the current challenge. Both are
ideal functionalities; the import does not verify concrete cryptography or assign
simulation costs.

The task explores consensus designs with setup-free, post-quantum motivations by
composing protocol components under explicit ideal interfaces. Participants can
change message ordering, dissemination, leader selection, and overlap of
independent work while proving the complete protocol's fixed certificate.
Authenticated channels provide neither confidentiality nor transferable signatures.
Setup-free initialization supplies no trusted dealer, correlated secret setup,
pre-generated threshold keys, or common reference string.

## ASKS

A deal is identified by a dealer and a byte-string tag. Honest nodes activate a
deal before using it, receive notification of sharing, request reconstruction, and
request evaluations of `H(s || data)`. The functionality records calls and delivers
consistent results.

For an honest dealer, a hash value can be revealed only once a reconstruction
quorum has requested reconstruction. A fresh permitted value is sampled uniformly
from `[0, asksIntMax)`. Public parameters require `asksIntMax ≥ 2`, making the
baseline's success probability strictly positive. A reconstruction quorum must
contain a weak quorum, and a full quorum must suffice to reconstruct.

A Byzantine dealer may commit a finite table of chosen values for data labels at
deal creation. Values not fixed at commitment are sampled on reveal. This models
faulty dealers trying secrets before committing; the contract does not require
unbiased random-secret creation by faulty dealers. The exact adversarial steps and
reveal conditions are fixed by `AsksProbLStep` and `AsksRevealable`.

Fairness governs honest calls, qualifying deal delivery, and eligible evaluations.
The complete Das proof composes the ideal ASKS interface with imported TRO, RBC,
and cover-gather components. ASKS itself is not a proved concrete sharing protocol.

## CRH

`Digest` is a vector of 32 bytes. Honest and Byzantine nodes explicitly request
hash evaluations. The adversary can fix an unused digest for a fresh byte string
only after one of these requests; repeated evaluations return the fixed digest.
Byzantine requests are recorded in `CrhState.byzCalls`, including repeated calls.
Fair traces require at most `2^128` such requests in total across all Byzantine
nodes throughout the execution. This is a premise of the liveness contract,
not a per-node allowance or a simulator run limit.

The adversary still chooses the digest values. `crh_injective` proves collision
freedom among assigned entries. The finite table can exhaust all digests
(`CrhStuck`); the model then cannot assign a fresh digest. The fixed fairness rule
requires completion when a requested digest is already fixed or the functionality
is not stuck. It does not assume injectivity of a total function from arbitrary
strings to a finite digest domain.

This interface supplies binding, not random ranks or hiding. New candidate proofs
must respect the finite-domain behavior rather than assume fresh digests remain
available forever.

## Concrete security and costs

Protocol communication uses the imported authenticated public network semantics.
No signature, VRF, threshold-signature, or common-coin ideal oracle is added by this
import. Local randomness is represented by finite rational distributions.

Concrete post-quantum realizations, their setup and security arguments, and
calibration against deployed cryptography are outside this challenge. The grader
provides executable ideal primitives and fixed modeled costs; see
[performance evaluation](performance-evaluation.md).
Participants prove correctness against the supplied ideal interfaces rather than
implement concrete cryptography. That proof alone does not establish concrete
security or correctness of the compiled execution machinery. See
[baseline import](baseline-import.md) and [the execution boundary](c-simulator.md#execution-assumptions).
