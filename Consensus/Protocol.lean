import Consensus.Parameters
import Consensus.Protocol.Interface

namespace Consensus
/-- A protocol family over public parameters. Fault assignments are not protocol inputs. -/
abbrev Submission := (p : Parameters) → @MvaImpl p.input
end Consensus
