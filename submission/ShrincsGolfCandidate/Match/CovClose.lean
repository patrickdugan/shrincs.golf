import ShrincsGolfCandidate.Match.CodeWCovLoad
import ShrincsGolfCandidate.Match.NumSec
import ShrincsGolfCandidate.S2795.Closing
import ShrincsGolfCandidate.Match.CodeWCovGame
import ShrincsGolfCandidate.Match.CodeWCovValue
import ShrincsGolfCandidate.Match.CodeWCovSecond
import ShrincsGolfCandidate.Match.CodeWCovFire
import ShrincsGolfCandidate.Match.CodeWCovHalf
import ShrincsGolfCandidate.Match.CodeWCovTail
import ShrincsGolfCandidate.Match.CodeWCovClose
import ShrincsGolfCandidate.Match.CodeWTables
import ShrincsGolfCandidate.Match.WinClose

/-! # The bill with the weighted tables (`CodeWBill.lean`)

The only file of the bound that imports the tables. -/
namespace ShrincsGolfCandidate.KeyW.Security
theorem tableFacts : TableFacts :=
  let t := CodeW.tableFacts
  ⟨t.mean, t.far, t.split16, t.split32, t.split64⟩
end ShrincsGolfCandidate.KeyW.Security

section E1CovLoad

/-! # Load weights at 2,760 (`CovLoad.lean`)

The names of `CodeWCovLoad.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. The tables of 2,762 (`S2795.Sheet`, `S2795.Security.tableFacts`) and its firewall `S2795.Fire.gB` are no longer used. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Sheet
export ShrincsGolfCandidate.KeyW.Sheet (Z1 Z3 Z npos acc c q B Zm Zw Y ex1 ex2 ex_ok pe wy sh far last muLo muHi off D kap path shift Bs price half
  own slot LD s3 sm at2 Mt Mf Pu Hc Lc fr fire cdv expsum sheet_acc)

open ShrincsGolf in
/-- Sheet and scheme agree. Layer 0 has no counter search: its offers are those of the few-time tops (`mTop 4`, `mF`). -/
theorem sheet_params : Z = Z_POS ∧ LD = LIFETIME + EARLY_CAPM ∧ Match2769.K_MSG = HMSG_K ∧ Match2769.Q2 = HMSG_Q2 ∧ Match2769.T_MSG = HMSG_T ∧ Match2769.KH = K_HIT_144 ∧
    ∀ l < 4, Match2769.N l = htN l ∧ Match2769.deep l = htDeep l ∧ Match2769.L l = htL l ∧ Match2769.w l = htW l ∧ Match2769.V l = htV l ∧ B l = htB l ∧
      Match2769.NX l = N_HTX l ∧ Match2769.NS l = N_SKIP l ∧ Match2769.CT l = htCarryT l ∧ htMaxCtr l = 1 ∧ (if l = 0 then Match2769.CR l + 100 = mTop 4 else Match2769.CR l + 100 = mTop (l - 1)) ∧
      Match2769.fs l = failStrong l ∧ Match2769.fw l = failWeak l := by decide +kernel
end ShrincsGolfCandidate.S2769.Sheet

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (ofQ Salt TableFacts ofQ_nat ofQ_mono ofQ_pow ofQ_mul ofQ_add twoTier_avg ofQ_pow_inv thE)
end ShrincsGolfCandidate.S2769.Security

namespace ShrincsGolfCandidate.S2769.Cen
export ShrincsGolfCandidate.KeyW.Cen (peak expsum_le binom_le cdv_le lst_ofFn lst sum_layer qtop qmul qone mC_ofQ qzero qsum qnat mL_ofQ qmono qadd
  acc_le mB_nonneg s3_eq mB get_ofFn avg_mono class_split mean_le gam pay hiB sm_eq gam_one qpow covR_nonneg covR_far covR covR_nil covR_le cross_le
  sum_le_one ndL cross_nonneg covT cross covR_zero sqD ndL_nil ndL_nonneg qle covT_sq fr_nums ld covDir_fr sqD_nonneg covT_nonneg mC mL mC_mono mC_add
  mC_mul mC_mul' mC_const mL_mono at1 at1_cons Law ev_const ev_mul ev_sum oth oth2 oth_eq oth2_comm max_le_centred_real ev_max_le_shift
  ev_max_le_centred_ofReal opened_mono coveredD_mono not_coveredD_empty coveredD_congr covDir_nonneg covDir_le_one covDir_mono covDir_empty Wds
  pathEquiv covDir_eq card_path pathCov_nonneg sq_mean split_path choice_lt tri two owner_succ owner_tri owner_two F5 five five_inj fiveEquiv share
  opn opn_card mem_opn ful mem_ful ful_card use use_card levels owner_lt covered_use covDir_le wy mt dg m2X ex_le pe_le Y_facts slot_facts slk slk_one
  peak_all load_gen load_le load_enn)
end ShrincsGolfCandidate.S2769.Cen

namespace ShrincsGolfCandidate.S2769.Cen
-- Steps of `Law`, as in the 2,790 proof.
export ShrincsGolfCandidate.S2795.Cen (Law.step Law.oth_le Law.add_oth Law.eq_load Law.ge_load Law.le_loads Law.step2 Law.two Law.second)
end ShrincsGolfCandidate.S2769.Cen

end E1CovLoad

section E1CovGame

/-! # The digest game at 2,760 (`CovGame.lean`)

The names of `CodeWCovGame.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (histAt covL covDL HalfBad RootBad histAt_mono covL_mono IsKey tape cE WFacts FireFact leafOf alive pLeaf
  FailLaw halfCost)
end ShrincsGolfCandidate.S2769.Security

namespace ShrincsGolfCandidate.S2769.Cen
export ShrincsGolfCandidate.KeyW.Cen (chs histAt_eq rr gdEquiv rr_sum law sh_lt own_sh slot_sh card_class rr_le sum_class wgt_le rr_cases ev_loads
  ev_last sh_nonneg ev_all ev_diag nd cov_le Ycov_le)
end ShrincsGolfCandidate.S2769.Cen

end E1CovGame

section E1CovValue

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

end E1CovValue

section E1CovSecond

/-! # Second moment at 2,760 (`CovSecond.lean`)

The names of `CodeWCovSecond.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Cen
export ShrincsGolfCandidate.KeyW.Cen (nd_eq all_eq ev_mt ev_dg crossSum second_core weak_value)
end ShrincsGolfCandidate.S2769.Cen

end E1CovSecond

section E1CovFire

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

end E1CovFire

section E1CovHalf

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
  card_P64 sh_two mem_P64 sheet_M sheet_n sheet_ind sheet_root_sum halfBad_le_proof rootBad_le_proof)
end ShrincsGolfCandidate.S2769.Half

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (hb halfBad_le rootBad_le)
end ShrincsGolfCandidate.S2769.Security

end E1CovHalf

section E1CovTail

/-! # Failed leaves at 2,760 (`CovTail.lean`)

The names of `CodeWCovTail.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Tail
export ShrincsGolfCandidate.KeyW.Tail (tail_with_cap tail_stirling_ratio tail_num one_add_pow_le_two sum_snd prob_le card_le sum_snd2 fibre_le
  exists_layer nLeaf bw pR pR_nonneg layer t0 t3s t3w sum_strong sum_weak loss_strong loss_weak pos_lt leaf sum_lw1 sum_lw3 lw_le slot_le ext_pos
  sum_slot upper g1 g2 g3 slot_le1 fibre leaves pR_eq tail_le core)
end ShrincsGolfCandidate.S2769.Tail

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (alive_tail)
end ShrincsGolfCandidate.S2769.Security

end E1CovTail

section E1CovClose

/-! # The bill at 2,760 (`CovClose.lean`)

The names of `CodeWCovClose.lean` (namespace `KeyW`: weighted middle code, tables `CodeW.Sheet`, firewall `CodeW.Fire`, positions and
digests of `SkelCodec.lean`, numbers `Match2769` of `NumSec.lean`) under the names of the 2,790 proof (namespace `S2769`), so that the files
that import this one keep their text. -/

set_option exponentiation.threshold 100000000
set_option maxRecDepth 100000

namespace ShrincsGolfCandidate.S2769.Security
export ShrincsGolfCandidate.KeyW.Security (tableFacts Btot rateA rateB charges_c numbers betaQ betaQ_le keyCost r97_le halfCost_le any_key)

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

/-- **The bill**, with the weighted tables `CodeW.tableFacts`, from the window bill `WinBill94` (`Win/WinBill94.lean`). -/
theorem bill_le (hW : KeyW.Security.WinBill94) {Env : Type} (σ : ProbComp Env) (fails : Env → Set (Fin 4 × Nat)) (P : Env → Prm Salt GoodDigest)
    (A : Env → Adv Salt Message GoodDigest) (hF : FailLaw σ fails) (hP : ∀ e, IsKey (alive (fails e)) (P e))
    {Q : Nat} (h1 : Q_KEYGEN ≤ Q) (h2 : Q ≤ 2 ^ 127) :
    (1 + ofQ (1 / 2 ^ 80)) * expectedValue σ (fun e => keyCost (P e) (A e) Q) + ofQ (1 / 2 ^ 145) ≤ (Q : ℝ≥0∞) / 2 ^ 127 :=
  KeyW.Security.bill_le_of_winBill94 hW tableFacts σ fails P A hF hP h1 h2

end ShrincsGolfCandidate.S2769.Security

end E1CovClose
