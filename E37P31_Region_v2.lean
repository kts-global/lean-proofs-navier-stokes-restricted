import E37P31_Sobolev_v3
import E37P30_Plug_v2

set_option autoImplicit false

open MeasureTheory Set Filter
open OpenObligations.Torus OpenObligations.Torus.Energy OpenObligations.Torus.NC OpenObligations.Torus.Fidelity
open scoped BigOperators Real

namespace Jacobs.Geometry.Periodic

open Jacobs.Geometry.Strain (barrier)
open Jacobs.Geometry.Continuation (grad_unbounded gradSq_continuousOn)

lemma trace_Sm {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (p : R3) : ∑ i, Sm f i i p = 0 := by
  have h3' : InHs (2 + 1) f := by norm_num; exact h3
  have sd : ∀ i a, Summable fun k => ‖dF i f k a‖ := fun i a => summ_coeff (inHs_dF h3' i) a
  have h : ser (fun k => dF 0 f k 0) p + ser (fun k => dF 1 f k 1) p + ser (fun k => dF 2 f k 2) p = 0 := by
    unfold ser
    rw [← Summable.tsum_add (summ_ser (sd 0 0) p).of_norm (summ_ser (sd 1 1) p).of_norm,
      ← Summable.tsum_add ((summ_ser (sd 0 0) p).of_norm.add (summ_ser (sd 1 1) p).of_norm)
        (summ_ser (sd 2 2) p).of_norm]
    refine (tsum_congr fun k => ?_).trans tsum_zero
    have h0 := hd k
    rw [Fin.sum_univ_three] at h0
    unfold dF
    linear_combination (2 * (π:ℂ) * Complex.I * ec k p) * h0
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.zero_re] at this
  rw [Fin.sum_univ_three]
  unfold Sm U
  linarith

noncomputable def strainField (f : Field) (h4 : InHs 4 f) (hd : DivFree f) : Per3 where
  S := Sm f
  DS := fun v => Sm (dF v f)
  cS := fun i j => cont_Sm h4 i j
  cD := fun v i j => cont_Sm_dF h4 v i j
  d1 := fun i j x y z => hasDeriv_S1 h4 i j x y z
  d2 := fun i j x y z => hasDeriv_S2 h4 i j x y z
  d3 := fun i j x y z => hasDeriv_S3 h4 i j x y z
  p1 := fun i j y z => per_S1 h4 i j y z
  p2 := fun i j x z => per_S2 h4 i j x z
  p3 := fun i j x y => per_S3 h4 i j x y
  symm := fun p i j => by unfold Sm; ring
  trace := fun p => trace_Sm (inHs3_of4 h4) hd p

theorem stretching_periodic {ν l : ℝ} (hν : 0 < ν) (l0 : 0 < l) (l1 : l < 1) {f : Field} (h4 : InHs 4 f)
    (hd : DivFree f) (hr : IsRealField f) :
    stretching f ≤ ν * lapSq f + gradSq f ^ 3 / (2916 * l ^ 2 * ν ^ 3)
      + √(gradSq f) ^ 3 / √(27 * (1 - l)) := by
  have h3 := inHs3_of4 h4
  have m0 : 0 < 1 - l := by linarith
  have eE : (strainField f h4 hd).E = gradSq f / 2 := by
    rw [← grad_strain h3 hd hr]
    have e : (strainField f h4 hd).n2 = fun p => ∑ i, ∑ j, Sm f i j p ^ 2 := rfl
    have it : ∀ i j, Integrable (fun p => Sm f i j p ^ 2) box := fun i j => integrable_box _ ((cont_Sm h4 i j).pow 2)
    unfold Per3.E
    rw [e]
    show ∫ p, ∑ i, ∑ j, Sm f i j p ^ 2 ∂box = _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => it i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => it i j
  have eD : (strainField f h4 hd).D = lapSq f / 2 := by
    rw [← lap_strain h4 hd hr]
    unfold Per3.D Per3.M
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : (strainField f h4 hd).mv v = fun p => ∑ i, ∑ j, Sm (dF v f) i j p ^ 2 := rfl
    have it : ∀ i j, Integrable (fun p => Sm (dF v f) i j p ^ 2) box := fun i j =>
      integrable_box _ ((cont_Sm_dF h4 v i j).pow 2)
    rw [e]
    show ∫ p, ∑ i, ∑ j, Sm (dF v f) i j p ^ 2 ∂box = _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => it i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => it i j
  have s := (strainField f h4 hd).static hν l0 l1
  have e0 : (strainField f h4 hd).det = fun p => (Matrix.of fun i j => Sm f i j p).det := rfl
  rw [e0, eE, eD] at s
  have le : stretching f ≤ 4 * |∫ p, (Matrix.of fun i j => Sm f i j p).det ∂box| := by
    rw [stretching_eq_det h3 hd hr]
    have := neg_abs_le (∫ p, (Matrix.of fun i j => Sm f i j p).det ∂box)
    linarith
  have G0 : 0 ≤ gradSq f := tsum_nonneg fun k =>
    mul_nonneg (by unfold waveSq modeSq; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have e1 : 2 * (gradSq f / 2) ^ 3 / (729 * l ^ 2 * ν ^ 3) = gradSq f ^ 3 / (2916 * l ^ 2 * ν ^ 3) := by
    have : l ≠ 0 := l0.ne'
    have : ν ≠ 0 := hν.ne'
    field_simp
    ring
  have e2 : √(8 / 27) * √(gradSq f / 2) ^ 3 / √(1 - l) = √(gradSq f) ^ 3 / √(27 * (1 - l)) := by
    have t2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have a : √(8 / 27 : ℝ) = √2 ^ 3 / √27 := by
      rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 8), show (8:ℝ) = 2 ^ 2 * 2 by norm_num,
        Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2), pow_succ, t2]
    have b : √(gradSq f / 2) = √(gradSq f) / √2 := Real.sqrt_div G0 2
    have c : √(27 * (1 - l)) = √27 * √(1 - l) := Real.sqrt_mul (by norm_num) _
    have n2 : √2 ≠ 0 := by positivity
    have n27 : √27 ≠ 0 := by positivity
    have nl : √(1 - l) ≠ 0 := (Real.sqrt_pos.2 m0).ne'
    rw [a, b, c, div_pow]
    field_simp
  rw [e1, e2] at s
  linarith

theorem region_periodic {ν l M G0 : ℝ} (hν : 0 < ν) (l0 : 0 < l) (l1 : l < 1) {a : Field}
    (hs : ∀ r, InHs r a) (hd : DivFree a) (hr : IsRealField a) (hG : 0 < G0)
    (hstart : gradSq a + 2 * √M / √(27 * (1 - l)) * (hsNormSq 0 a / (2 * ν)) ≤ G0)
    (hsmall : 1 / (1458 * l ^ 2 * ν ^ 3) * G0 * (hsNormSq 0 a / (2 * ν)) < 1)
    (hroom : G0 / (1 - 1 / (1458 * l ^ 2 * ν ^ 3) * G0 * (hsNormSq 0 a / (2 * ν))) < M) :
    ∃ u : ℝ → Field, ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a u ∧ gradSq (u T) ≤ M := by
  have m0 : 0 < 1 - l := by linarith
  set k : ℝ := 1 / (1458 * l ^ 2 * ν ^ 3) with hk
  have k0 : 0 ≤ k := by positivity
  set B : ℝ := hsNormSq 0 a / (2 * ν) with hB
  have B0 : 0 ≤ B := div_nonneg (hsNormSq_nn 0 a) (by positivity)
  have G0nn : ∀ f : Field, 0 ≤ gradSq f := fun f => tsum_nonneg fun k =>
    mul_nonneg (by unfold waveSq modeSq; positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set c : ℝ := √M / √(27 * (1 - l)) with hc
  have c0 : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hstart' : gradSq a + 2 * c * B ≤ G0 := by
    refine le_trans (le_of_eq ?_) hstart
    rw [hc]; ring
  have den : 0 < 1 - k * G0 * B := by linarith
  have a_lt : gradSq a < M := by
    have h1 : gradSq a ≤ G0 := by
      have : 0 ≤ 2 * c * B := mul_nonneg (mul_nonneg (by norm_num) c0) B0
      linarith
    have h2 : G0 ≤ G0 / (1 - k * G0 * B) :=
      le_div_self hG.le den (by have : 0 ≤ k * G0 * B := mul_nonneg (mul_nonneg k0 hG.le) B0; linarith)
    linarith
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 ν (by norm_num) hν a (hs 2) hd
  have bound : ∀ t : ℝ, 0 ≤ t → (∀ s ∈ Icc 0 t, MildSolution 2 ν s a u) → gradSq (u t) ≤ M := by
    intro t t0 hm
    have hu := hm t (right_mem_Icc.2 t0)
    have gc := gradSq_continuousOn hν t0 hs hu
    have start : gradSq (u 0) = gradSq a := by rw [hu.initial]
    by_contra hcon
    push Not at hcon
    set Z : Set ℝ := Icc 0 t ∩ (fun s => gradSq (u s)) ⁻¹' Ici M with hZ
    have Zc : IsCompact Z := isCompact_Icc.of_isClosed_subset
      (gc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
    have Zne : Z.Nonempty := ⟨t, right_mem_Icc.2 t0, hcon.le⟩
    obtain ⟨τ, hτ⟩ := Zc.exists_isLeast Zne
    have τI : τ ∈ Icc 0 t := hτ.1.1
    have τM : M ≤ gradSq (u τ) := hτ.1.2
    have eqM : gradSq (u τ) = M := by
      have iv := intermediate_value_Icc (f := fun s => gradSq (u s)) τI.1 (gc.mono (Icc_subset_Icc le_rfl τI.2))
      have : M ∈ Icc (gradSq (u 0)) (gradSq (u τ)) := ⟨by rw [start]; exact a_lt.le, τM⟩
      obtain ⟨s, sI, se⟩ := iv this
      have se' : gradSq (u s) = M := se
      have sZ : s ∈ Z := ⟨⟨sI.1, sI.2.trans τI.2⟩, le_of_eq se'.symm⟩
      have : τ = s := le_antisymm (hτ.2 sZ) sI.2
      rw [this]; exact se'
    have leM : ∀ s ∈ Icc 0 τ, gradSq (u s) ≤ M := by
      intro s sI
      by_contra h
      push Not at h
      have sZ : s ∈ Z := ⟨⟨sI.1, sI.2.trans τI.2⟩, h.le⟩
      have : s = τ := le_antisymm sI.2 (hτ.2 sZ)
      rw [this, eqM] at h
      exact lt_irrefl _ h
    have mass : ∀ s ∈ Icc 0 τ, ∫ x in (0:ℝ)..s, gradSq (u x) ≤ B := by
      intro s sI
      have en := (energy_identity sI.1 hν (hm s ⟨sI.1, sI.2.trans τI.2⟩) hd hr).2
      have n0 := hsNormSq_nn 0 (u s)
      rw [hB, le_div_iff₀ (by positivity)]
      linarith
    have feed : ∀ s ∈ Icc 0 τ, gradSq (u s) ≤ G0 + ∫ x in (0:ℝ)..s, k * gradSq (u x) ^ 3 := by
      intro s sI
      have st : s ∈ Icc 0 t := ⟨sI.1, sI.2.trans τI.2⟩
      have hms := hm s st
      obtain ⟨iH, iS, hbal⟩ := gradient_balance sI.1 hν hms hd hr
      have gcs := gc.mono (Icc_subset_Icc (le_refl (0:ℝ)) st.2)
      have iG1 : IntervalIntegrable (fun x => gradSq (u x)) volume 0 s := gcs.intervalIntegrable_of_Icc sI.1
      have iG3 : IntervalIntegrable (fun x => gradSq (u x) ^ 3) volume 0 s := (gcs.pow 3).intervalIntegrable_of_Icc sI.1
      have pw : ∀ x ∈ Icc 0 s, stretching (u x)
          ≤ ν * lapSq (u x) + k / 2 * gradSq (u x) ^ 3 + c * gradSq (u x) := by
        intro x xI
        have xτ : x ∈ Icc 0 τ := ⟨xI.1, xI.2.trans sI.2⟩
        have f4 : InHs 4 (u x) := by
          rcases eq_or_lt_of_le xI.1 with h | h
          · rw [← h, hms.initial]
            exact hs 4
          · exact OpenObligations.Torus.Smooth.K6_smoothing 2 ν s (by norm_num) hν a u hms 4 x ⟨h, xI.2⟩
        have fd : DivFree (u x) := Jacobs.Geometry.Preserve.divFree_preserved 2 ν s a u hms hd x xI
        have fr : IsRealField (u x) :=
          Jacobs.Geometry.Preserve.real_preserved 2 ν s a u (by norm_num) hν hms hr x xI
        have b := stretching_periodic hν l0 l1 f4 fd fr
        have Gx := G0nn (u x)
        have h3 : √(gradSq (u x)) ^ 3 ≤ √M * gradSq (u x) := by
          rw [pow_succ, Real.sq_sqrt Gx, mul_comm]
          exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (leM x xτ)) Gx
        have h4 : √(gradSq (u x)) ^ 3 / √(27 * (1 - l)) ≤ c * gradSq (u x) := by
          rw [hc, div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg _)
        have e : gradSq (u x) ^ 3 / (2916 * l ^ 2 * ν ^ 3) = k / 2 * gradSq (u x) ^ 3 := by
          have : l ≠ 0 := l0.ne'
          have : ν ≠ 0 := hν.ne'
          rw [hk]; field_simp; ring
        linarith
      have i1 : IntervalIntegrable (fun x => ν * lapSq (u x)) volume 0 s := iH.const_mul _
      have i2 : IntervalIntegrable (fun x => k / 2 * gradSq (u x) ^ 3) volume 0 s := iG3.const_mul _
      have i3 : IntervalIntegrable (fun x => c * gradSq (u x)) volume 0 s := iG1.const_mul _
      have hS := intervalIntegral.integral_mono_on sI.1 iS ((i1.add i2).add i3) pw
      rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hS
      have mc := mul_le_mul_of_nonneg_left (mass s sI) c0
      rw [intervalIntegral.integral_const_mul]
      linarith
    have bar := barrier (G := fun s => gradSq (u s)) (k := k) (B := B) (G0 := G0) k0 τI.1 hG
      (gc.mono (Icc_subset_Icc le_rfl τI.2)) (fun s _ => G0nn _) feed mass hsmall τ (right_mem_Icc.2 τI.1)
    linarith
  by_cases htop : Tstar = ⊤
  · refine ⟨u, fun T hT => ?_⟩
    have hm : ∀ s ∈ Icc 0 T, MildSolution 2 ν s a u := fun s hs' =>
      hmax.mild s hs'.1 (by rw [htop]; exact ENNReal.ofReal_lt_top)
    exact ⟨hm T (right_mem_Icc.2 hT), bound T hT hm⟩
  exfalso
  refine grad_unbounded hν hs hd hr hmax htop M fun t t0 tT => bound t t0 fun s hs' => ?_
  exact hmax.mild s hs'.1 ((ENNReal.ofReal_lt_iff_lt_toReal hs'.1 htop).2 (lt_of_le_of_lt hs'.2 tT))

noncomputable def hstr (ν θ E1 : ℝ) : ℝ := (1 - θ ^ 2) * ν / (1 / (1458 * θ ^ 2 * ν ^ 3) * E1 + 1)
noncomputable def Kstr (ν θ E1 G1 : ℝ) : ℝ := 4 * (G1 + hstr ν θ E1) / (1 - θ ^ 2)
noncomputable def Lstr (ν θ E1 G1 : ℝ) : ℝ :=
  2 / √(27 * (1 - θ)) * √(Kstr ν θ E1 G1) * E1 / (2 * ν) / hstr ν θ E1

lemma hstr_pos {ν θ E1 : ℝ} (hν : 0 < ν) (θ0 : 0 < θ) (θ1 : θ < 1) (E10 : 0 ≤ E1) : 0 < hstr ν θ E1 := by
  have t : θ ^ 2 < 1 := pow_lt_one₀ θ0.le θ1 (by norm_num)
  unfold hstr
  refine div_pos (mul_pos (by linarith) hν) ?_
  have : 0 ≤ 1 / (1458 * θ ^ 2 * ν ^ 3) * E1 := mul_nonneg (by positivity) E10
  linarith

lemma Kstr_nn {ν θ E1 G1 : ℝ} (hν : 0 < ν) (θ0 : 0 < θ) (θ1 : θ < 1) (E10 : 0 ≤ E1) (G10 : 0 ≤ G1) :
    0 ≤ Kstr ν θ E1 G1 := by
  have t : θ ^ 2 < 1 := pow_lt_one₀ θ0.le θ1 (by norm_num)
  have h := hstr_pos hν θ0 θ1 E10
  unfold Kstr
  exact div_nonneg (by linarith) (by linarith)

open E37P22 Jacobs.Geometry.Centred Jacobs.Geometry.Dissipation Jacobs.Geometry.Transfer in
theorem family_strain {ν θ E1 G1 L : ℝ} (hν : 0 < ν) (θ0 : 0 < θ) (θ1 : θ < 1) (E10 : 0 ≤ E1) (G10 : 0 ≤ G1)
    (hsm : E1 * G1 ≤ θ ^ 4 * 2916 * ν ^ 4) (L1 : 1 ≤ L) (Lbig : Lstr ν θ E1 G1 ≤ L)
    (a : Field) (hs : ∀ r, InHs r a) (hd : DivFree a) (hr : IsRealField a)
    (hE : E37P20.eng a ≤ L⁻¹ * E1) (hG : gradSq a ≤ L * G1) :
    ∃ w : ℝ → Field, Fam ν a (L * Kstr ν θ E1 G1) w := by
  have L0 : 0 < L := lt_of_lt_of_le one_pos L1
  have t1 : θ ^ 2 < 1 := pow_lt_one₀ θ0.le θ1 (by norm_num)
  have h0 := hstr_pos hν θ0 θ1 E10
  have K0 := Kstr_nn hν θ0 θ1 E10 G10
  obtain ⟨b, hb⟩ : ∃ b : Fin 3 → ℝ, b = E37P8.meanB a := ⟨_, rfl⟩
  obtain ⟨v0, hv0⟩ : ∃ v0 : Field, v0 = E37P8.galF b 0 a := ⟨_, rfl⟩
  have vm : v0 0 = 0 := by
    funext i
    rw [hv0, hb]
    exact E37P8.galF_meanB_zero hr 0 i
  have vd : DivFree v0 := by rw [hv0]; exact E37P8.divFree_galF hd b 0
  have hD : Data v0 := by
    refine ⟨fun r => ?_, vd, ?_, vm⟩
    · rw [hv0]; exact E37P8.inHs_galF (hs r) b 0
    · rw [hv0]; exact E37P8.real_galF hr b 0
  have eE : total v0 = E37P20.eng a := by
    rw [← Jacobs.Geometry.Agmon.eng_total vm, hv0, Jacobs.Geometry.Whole.eng_galF]
  have eG : gradSq v0 = gradSq a := by rw [hv0]; exact E37P8.gradSq_galF b 0 a
  have eN : hsNormSq 0 v0 = E37P20.eng a := by
    have h := E37P20.eng_eq (hD.smooth 0)
    have z : modeE v0 0 = 0 := by simp [modeE, vm]
    rw [z, sub_zero] at h
    rw [← h, hv0, Jacobs.Geometry.Whole.eng_galF]
  have E0 : 0 ≤ E37P20.eng a := E37P20.eng_nonneg a
  have BL : hsNormSq 0 v0 / (2 * ν) ≤ L⁻¹ * E1 / (2 * ν) := by
    rw [eN]; exact div_le_div_of_nonneg_right hE (by positivity)
  have B0 : 0 ≤ hsNormSq 0 v0 / (2 * ν) := div_nonneg (hsNormSq_nn 0 v0) (by positivity)
  set h := hstr ν θ E1 with hh
  set K := Kstr ν θ E1 G1 with hK
  have G0pos : 0 < L * (G1 + h) := mul_pos L0 (by linarith)
  have hstart : gradSq v0 + 2 * √(L * K) / √(27 * (1 - θ)) * (hsNormSq 0 v0 / (2 * ν)) ≤ L * (G1 + h) := by
    have cn : 0 ≤ 2 * √(L * K) / √(27 * (1 - θ)) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    have s1 := mul_le_mul_of_nonneg_left BL cn
    set Y := 2 / √(27 * (1 - θ)) * √K * E1 / (2 * ν) with hY
    have Y0 : 0 ≤ Y := div_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)) E10) (by positivity)
    have s2 : 2 * √(L * K) / √(27 * (1 - θ)) * (L⁻¹ * E1 / (2 * ν)) = Y * (√L * L⁻¹) := by
      rw [hY, Real.sqrt_mul L0.le]; ring
    have s3 : √L * L⁻¹ ≤ 1 := by
      have : √L ≤ L := by
        rw [Real.sqrt_le_left L0.le]
        nlinarith
      rw [← div_eq_mul_inv, div_le_one L0]
      exact this
    have s4 : Y ≤ L * h := by
      have e : Y = Lstr ν θ E1 G1 * h := by
        unfold Lstr
        rw [← hh, ← hK, ← hY, div_mul_cancel₀ _ h0.ne']
      rw [e]
      exact mul_le_mul_of_nonneg_right Lbig h0.le
    have s5 : Y * (√L * L⁻¹) ≤ Y := mul_le_of_le_one_right Y0 s3
    rw [eG, mul_add]
    linarith
  set k : ℝ := 1 / (1458 * θ ^ 2 * ν ^ 3) with hk
  have k0 : 0 ≤ k := by positivity
  have small2 : k * (L * (G1 + h)) * (hsNormSq 0 v0 / (2 * ν)) ≤ (1 + θ ^ 2) / 2 := by
    have s1 := mul_le_mul_of_nonneg_left BL (mul_nonneg k0 G0pos.le)
    have e : k * (L * (G1 + h)) * (L⁻¹ * E1 / (2 * ν)) = k * G1 * E1 / (2 * ν) + k * h * E1 / (2 * ν) := by
      have : L ≠ 0 := L0.ne'
      field_simp
    have p1 : k * G1 * E1 / (2 * ν) ≤ θ ^ 2 := by
      have e1 : k * G1 * E1 / (2 * ν) = (E1 * G1) / (2916 * θ ^ 2 * ν ^ 4) := by
        have : θ ≠ 0 := θ0.ne'
        have : ν ≠ 0 := hν.ne'
        rw [hk]; field_simp; ring
      rw [e1, div_le_iff₀ (by positivity)]
      refine hsm.trans (le_of_eq ?_)
      ring
    have p2 : k * h * E1 / (2 * ν) ≤ (1 - θ ^ 2) / 2 := by
      have kE : 0 ≤ k * E1 := mul_nonneg k0 E10
      have e2 : k * h * E1 / (2 * ν) = (1 - θ ^ 2) / 2 * (k * E1 / (k * E1 + 1)) := by
        have : ν ≠ 0 := hν.ne'
        have : k * E1 + 1 ≠ 0 := by positivity
        rw [hh]; unfold hstr; rw [← hk]; field_simp
      rw [e2]
      refine mul_le_of_le_one_right (by linarith) ?_
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have small1 : k * (L * (G1 + h)) * (hsNormSq 0 v0 / (2 * ν)) < 1 := by linarith
  have room : L * (G1 + h) / (1 - k * (L * (G1 + h)) * (hsNormSq 0 v0 / (2 * ν))) < L * K := by
    have d : (1 - θ ^ 2) / 2 ≤ 1 - k * (L * (G1 + h)) * (hsNormSq 0 v0 / (2 * ν)) := by linarith
    have dp : 0 < (1 - θ ^ 2) / 2 := by linarith
    refine lt_of_le_of_lt (div_le_div_of_nonneg_left G0pos.le dp d) ?_
    have e : L * K = 2 * (L * (G1 + h) / ((1 - θ ^ 2) / 2)) := by
      have : 1 - θ ^ 2 ≠ 0 := by linarith
      rw [hK]; unfold Kstr; rw [← hh]; field_simp; ring
    have p : 0 < L * (G1 + h) / ((1 - θ ^ 2) / 2) := div_pos G0pos dp
    rw [e]; linarith
  obtain ⟨v, hv⟩ := region_periodic (M := L * K) (G0 := L * (G1 + h)) hν θ0 θ1 hD.smooth hD.div hD.real
    G0pos hstart small1 room
  obtain ⟨w, hw⟩ : ∃ w : ℝ → Field, w = fun t => E37P8.galF (fun i => -(b i)) t (v t) := ⟨_, rfl⟩
  have back : E37P8.galF (fun i => -(b i)) 0 v0 = a := by
    funext k i
    rw [hv0, E37P8.galF_time_zero, E37P8.galF_time_zero]
    by_cases hk : k = 0
    · simp only [hk, if_pos]
      push_cast
      ring
    · simp [hk]
  have hmild : ∀ T : ℝ, 0 ≤ T → MildSolution 2 ν T a w := by
    intro T hT
    have g := E37P8.galilean_mild_of_continuous hT (hv T hT).1 hD.div (fun i => -(b i))
      (E37P8.hs_cont_galF (hv T hT).1 (fun i => -(b i)))
    rw [back] at g
    rw [hw]; exact g
  have gE : ∀ t : ℝ, gradSq (w t) = gradSq (v t) := fun t => by
    rw [hw]; exact E37P8.gradSq_galF _ t (v t)
  have hgrad : ∀ t : ℝ, 0 ≤ t → gradSq (w t) ≤ L * K := fun t ht => by
    rw [gE]; exact (hv t ht).2
  have heng : ∀ t : ℝ, 0 ≤ t → E37P20.eng (w t) ≤ E37P20.eng a := by
    intro t ht
    have tI : t ∈ Icc (0:ℝ) t := right_mem_Icc.2 ht
    have c := cls_along hν (hv t ht).1 hD tI
    have e : E37P20.eng (w t) = total (v t) := by
      rw [hw]
      show E37P20.eng (E37P8.galF (fun i => -(b i)) t (v t)) = total (v t)
      rw [Jacobs.Geometry.Whole.eng_galF, Jacobs.Geometry.Agmon.eng_total c.mean]
    rw [e, ← eE]
    exact total_le hν (hv t ht).1 hD tI
  have hintG : ∀ T : ℝ, 0 ≤ T → ∫ s in (0:ℝ)..T, gradSq (w s) ≤ E37P20.eng a / (2 * ν) := by
    intro T hT
    have e := energy_along hν (hv T hT).1 hD (right_mem_Icc.2 hT)
    have nn := total_nn (v T)
    have f : (fun s => gradSq (w s)) = fun s => gradSq (v s) := funext gE
    rw [f, le_div_iff₀ (by positivity), ← eE]
    linarith
  exact ⟨w, hmild, hgrad, heng, hintG,
    Jacobs.Geometry.Whole.intH_of_bound hν a hs hd hr w hmild hgrad hintG⟩

end Jacobs.Geometry.Periodic

#print axioms Jacobs.Geometry.Periodic.stretching_periodic
#print axioms Jacobs.Geometry.Periodic.region_periodic
#print axioms Jacobs.Geometry.Periodic.family_strain
