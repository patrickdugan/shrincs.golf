import ShrincsGolfCandidate.Match.Machine.SrLazyTop
import ShrincsGolfCandidate.Match.Machine.SrLazyPut
import ShrincsGolfCandidate.Match.Machine.SrRead

/-! # Tree search, part 4: the lazy phase, without open statements -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr

open ShrincsGolf.Riscv RiscvZkvm.Rv64

theorem lazyTop {image : Image} {b : Word} (hb : SrAt image b) : LazyTop image b 212 126 :=
  Z.lazy_top hb (fun _ hT => Z.putS_all hb hT (read_spec hb hT)) (fun _ _ hT => Z.pairS_all hb hT) (fun _ hT => pair_spec hb hT)

end ShrincsGolfCandidate.S2769.Machine.Sr
