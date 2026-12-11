import ShrincsGolfCandidate.Match.CovTail
import ShrincsGolfCandidate.Match.CodeWBill
import ShrincsGolfCandidate.Match.CodeWCovFire
import ShrincsGolfCandidate.Match.CodeWCovSecond
import ShrincsGolfCandidate.Match.CovGame
import ShrincsGolfCandidate.Match.CodeWCovValue
import ShrincsGolfCandidate.Match.CodeWCovHalf

/-! # Half-known and known roots at 2,760 (`CovHalf.lean`)

The names of `CodeWCovHalf.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Half
export ShrincsGolfCandidate.KeyW.Half (K card_of_inj ev xor_cancel' card_ev card_of_shift un share_le pow_step hits_le okS f4B mem_sf oq_mono
  pr_nonneg prod_const' pr oq_nat twoB_nonneg K_bl pr_eq K_tw oq_nm oq_mul oq_add f4B_nonneg sf twoB oq_pow indB oq oneB oneB_nonneg card_sf HS Ex
  ev_owner ev_twin tw bl mem_tw mem_bl tw_card bl_card tw_ex two_ex two_card one one_ex one_disj child_cases Two One hs_union half_cases root_cases nd
  f4_events Draw slot_le gdE draw_le Hit hit_le hist hs_le direct_le two_le one_le f4_prob U_le U_64 all_le half_gen root_gen card_pos_all P64
  card_P64 sh_two mem_P64 sheet_M sheet_n sheet_ind sheet_root halfBad_le_proof rootBad_le_proof)
end ShrincsGolfCandidate.S2769.Half

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (hb halfBad_le rootBad_le)
end ShrincsGolfCandidate.S2769.Security

/-! # Value of the digest game at 2,760, strong tier (`CovValue.lean`)

The names of `CodeWCovValue.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Cen
export ShrincsGolfCandidate.KeyW.Cen (lo lo_eq far_eq hi_eq value_nums gam_oth muLo' varD heavy muLo_eq value_le top s3_nonneg last_nonneg ev_top
  ev_hi fire_div Zw_le strong_value_proof)
end ShrincsGolfCandidate.S2769.Cen

/-! # Second moment at 2,760 (`CovSecond.lean`)

The names of `CodeWCovSecond.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Cen
export ShrincsGolfCandidate.KeyW.Cen (nd_eq all_eq ev_mt ev_dg crossSum second_core weak_value)
end ShrincsGolfCandidate.S2769.Cen

/-! # Firewall and second moment at 2,760 (`CovFire.lean`)

The names of `CodeWCovFire.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Fire
export ShrincsGolfCandidate.KeyW.Fire (gap gB gap_tab mN tN tN_nonneg f4b F4 f4_le pb_eq gapL_nil foldl_sum gapL_nonneg gapL gap_nonneg gap_le_one wE
  wF fireK wF_nonneg wE_le loadF loadF_enn ev_loadF nd_le fireFact_of)
/-- The firewall gap of `NumSec.lean` (`Gt`) is the table `CodeW.Fire.tabN` that `CodeWFireNum.gap_tab` proves against the weighted `Mt`. -/
theorem same_gap : Match2769.Gt = ShrincsGolfCandidate.CodeW.Fire.tabN ∧ Match2769.gB = gB := ⟨rfl, rfl⟩
end ShrincsGolfCandidate.S2769.Fire

namespace ShrincsGolfCandidate.S2769.Cross
export ShrincsGolfCandidate.KeyW.Cross (cT cT_nonneg sum_true cross_nil cross_pt ndL_gap cross_mean xB xK xM m2C xM_nonneg crossSum_le
  strong_second_cross weak_facts_cross)
end ShrincsGolfCandidate.S2769.Cross

/-! # The bill at 2,760 (`CovClose.lean`)

The names of `CodeWCovClose.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (tableFacts Btot rateA rateB charges_c Q_MIN numbers betaQ betaQ_le keyCost r97_le halfCost_le any_key)

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 ShrincsGolfCandidate.Bgs4.Ext2899.EarlyTail
open scoped BigOperators ENNReal

/-- The firewall with the weighted tables (`CodeWFireNum.gap_tab`, table `CodeW.Fire.tabN`). -/
theorem fireFact : FireFact := KeyW.Security.fireFact tableFacts

theorem strong_key {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zm ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ ofQ (betaQ Q) :=
  KeyW.Security.strong_key tableFacts hP hS A hQ

theorem weak_key {S : Finset HTPos} {P : Prm Salt GoodDigest} (hP : IsKey S P) (hS : Sheet.Zw ≤ wgt S)
    (A : Adv Salt Message GoodDigest) {Q : Nat} (hQ : Q ≤ 2 ^ 127) : keyCost P A Q ≤ 5 * ofQ (betaQ Q) :=
  KeyW.Security.weak_key tableFacts hP hS A hQ

/-- **The bill**, with the weighted tables `CodeW.tableFacts`. -/
theorem bill_le {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (A : Env → Adv Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (h1 : Q_MIN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  KeyW.Security.bill_le tableFacts σ fails P A hF hP h1 h2

end ShrincsGolfCandidate.S2769.Security
