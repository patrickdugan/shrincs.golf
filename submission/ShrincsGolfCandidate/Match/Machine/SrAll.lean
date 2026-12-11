import ShrincsGolfCandidate.Match.Machine.SrTopEnd

/-! # The tree search program meets `MsSpec3` (no offers: the top tree), in the sign image and in the keygen image -/

namespace ShrincsGolfCandidate.S2769.Machine.Sr.TopE

theorem pos40 : Pos40 := fun h h4 => by
  cases h with
  | ht _ _ _ hl _ => omega
  | fts _ _ _ _ _ hp => exact hp

theorem ms_spec_sign : MsSpec3 signImage SG_PC_ms_search := ms_sign pos40
theorem ms_spec_keygen_safe : MsSpecKGSafe keygenImage KG_PC_ms_search := ms_keygen_safe pos40
theorem ms_spec_keygen : MsSpecKG keygenImage KG_PC_ms_search := ms_keygen pos40

end ShrincsGolfCandidate.S2769.Machine.Sr.TopE
