import ConsensusSim.Runtime
import ConsensusCandidate.Protocol

/-!
Organizer-owned export module, adapted to BFT_simulator.

This is the only organizer module elaborated after candidate code, and it contains one command. The
command declares `ConsensusSim.Adapter.sessionNew`, exported as `sim_session_new`:

    fun n q w m samples _seed =>
      ConsensusSim.Runtime.sessionOf ConsensusCandidate.protocol n q w m samples

Every other function of the ABI, the sampler and the parameter checks are in `ConsensusSim.Runtime`,
which imports no candidate code. The verifier checks that `Consensus.Challenge.submission` is
definitionally `ConsensusCandidate.protocol`.
-/
consensus_sim_bind_candidate_protocol
