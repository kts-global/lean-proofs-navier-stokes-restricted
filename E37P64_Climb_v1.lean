import E37P64_Tail_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open Jacobs.Geometry.HighSelf
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Climb

variable {T : ℝ} {u₀ : Field} {u : ℝ → Field} {Tstar : ENNReal} {Λ : ℝ}

lemma major (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) :
    ∃ S : Mode → ℝ, Summable S ∧ (∀ k, 0 ≤ S k) ∧ ∀ t ∈ Icc (0:ℝ) T, ∀ k, be (u t) k ≤ S k := by
  obtain ⟨B, sB, hB⟩ := Jacobs.Geometry.Moments.majorant one_pos hu hD 3
  have sL := (E37P20.lattice_sum_bound one_pos).1
  refine ⟨fun k => (E37P20.lamT 1 k + |B k|) / 2, (sL.add sB.abs).div_const 2,
    fun k => by have := E37P20.lamT_nonneg 1 k; positivity, fun t ht k => ?_⟩
  have L0 := E37P20.lamT_nonneg 1 k
  have B0 := abs_nonneg (B k)
  by_cases hk : k = 0
  · have : be (u t) k = 0 := by
      unfold be; rw [hk, rho_eq]; simp [modeSq]
    rw [this]; positivity
  have b := ((le_abs_self _).trans (hB t ht k).1).trans (le_abs_self _)
  have m1 := modeSq_one hk
  have E0 := modeE_nn (u t) k
  have sq := be_sq (u t) k
  have pi1 : (1:ℝ) ≤ 8 * π ^ 4 := by
    have p3 := Real.pi_gt_three
    have p2 : (9:ℝ) ≤ π ^ 2 := by nlinarith
    nlinarith
  have lam : E37P20.lamT 1 k * (modeSq k * (modeSq k + 1 ^ 2)) = 1 := by
    unfold E37P20.lamT
    rw [if_neg hk]
    exact inv_mul_cancel₀ (by positivity)
  have w2 : modeSq k * (modeSq k + 1 ^ 2) ≤ waveSq k ^ 2 := by
    unfold waveSq
    have : modeSq k * (modeSq k + 1 ^ 2) ≤ 2 * modeSq k ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right pi1 (by positivity : (0:ℝ) ≤ 2 * modeSq k ^ 2)]
  have one : 1 ≤ E37P20.lamT 1 k * waveSq k ^ 2 := by
    exact lam.symm.le.trans (mul_le_mul_of_nonneg_left w2 L0)
  have W0 := OpenObligations.Torus.Energy.waveSq_nn k
  have key : be (u t) k ^ 2 ≤ E37P20.lamT 1 k * |B k| := by
    rw [sq]
    have a := mul_le_mul_of_nonneg_left b L0
    refine le_trans ?_ a
    have c := mul_le_mul_of_nonneg_right one (mul_nonneg W0 E0)
    nlinarith [c]
  have bn := be_nn (u t) k
  refine (pow_le_pow_iff_left₀ bn (by positivity) two_ne_zero).1 (key.trans ?_)
  nlinarith [sq_nonneg (E37P20.lamT 1 k - |B k|)]

section continuity

variable (hT : 0 ≤ T) (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀)
include hT hu hD

omit hD in
lemma em_cont (k : Mode) : ContinuousOn (fun t => HighSelf.em (u t) k) (Icc 0 T) := (modeE_cont hT hu k).sqrt

omit hD in
lemma emh_cont (Λ : ℝ) (k : Mode) : ContinuousOn (fun t => HighSelf.em (highF Λ (u t)) k) (Icc 0 T) := by
  by_cases h : waveSq k ≤ Λ ^ 2
  · refine (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 T)).congr fun t _ => ?_
    rw [em_high, if_pos h]
  · refine (em_cont hT hu k).congr fun t _ => ?_
    rw [em_high, if_neg h]

lemma mean_along {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : u t 0 = 0 := (cls_along one_pos hu hD ht).mean

lemma x0_cont : ContinuousOn (fun t => x0 (u t)) (Icc 0 T) := by
  obtain ⟨S, sS, _, hS⟩ := major hu hD
  refine continuousOn_tsum (fun k => em_cont hT hu k) sS fun k t ht => ?_
  rw [Real.norm_of_nonneg (HighSelf.em_nn _ _)]
  exact (em_le_be (mean_along hT hu hD ht) k).trans (hS t ht k)

lemma x1_cont (Λ : ℝ) : ContinuousOn (fun t => x1 Λ (u t)) (Icc 0 T) := by
  obtain ⟨S, sS, _, hS⟩ := major hu hD
  refine continuousOn_tsum (fun k => continuousOn_const.mul (emh_cont hT hu Λ k)) sS fun k t ht => ?_
  rw [Real.norm_of_nonneg (be_nn _ _)]
  exact (be_high_le k).trans (hS t ht k)

lemma xt_cont : ContinuousOn (fun t => xt (u t)) (Icc 0 T) := by
  obtain ⟨S, sS, _, hS⟩ := major hu hD
  refine continuousOn_tsum (fun k => continuousOn_const.mul (em_cont hT hu k)) sS fun k t ht => ?_
  rw [Real.norm_of_nonneg (be_nn _ _)]
  exact hS t ht k

lemma chi_cont (Λ : ℝ) : ContinuousOn (fun t => chi Λ (u t)) (Icc 0 T) := by
  obtain ⟨S, sS, _, hS⟩ := major hu hD
  refine continuousOn_tsum (fun k => (emh_cont hT hu Λ k).div_const _) sS fun k t ht => ?_
  rw [Real.norm_of_nonneg (chi_term_nn k)]
  exact ((chi_term_le k).trans (em_le_be (mean_along hT hu hD ht) k)).trans (hS t ht k)

end continuity

lemma head_le {S g : Mode → ℝ} (sS : Summable S) (sg : Summable g) (le : ∀ k, g k ≤ S k) (F : Finset Mode) :
    ∑' k, g k ≤ ∑ k ∈ F, g k + (∑' k, S k - ∑ k ∈ F, S k) := by
  have a := (sS.sub sg).sum_le_tsum F fun k _ => sub_nonneg.2 (le k)
  rw [sS.tsum_sub sg, Finset.sum_sub_distrib] at a
  linarith

lemma one_mode {m x c ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (m0 : 0 ≤ m) (c0 : 0 ≤ c)
    (hx : |x| ≤ ρ * Real.sqrt m * c) :
    (-(2 * 1) * (ρ ^ 2 * m) - 2 * x) / (2 * Real.sqrt (ε ^ 2 + m)) / ρ ≤ c - ρ * Real.sqrt m + ε * ρ := by
  obtain ⟨e, he⟩ : ∃ e, e = Real.sqrt m := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (ε ^ 2 + m) := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; exact Real.sqrt_nonneg _
  have e2 : e ^ 2 = m := by rw [he]; exact Real.sq_sqrt m0
  have q0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.2 (by positivity)
  have q2 : q ^ 2 = ε ^ 2 + m := by rw [hq]; exact Real.sq_sqrt (by positivity)
  rw [← he] at hx ⊢
  rw [← hq, div_div, div_le_iff₀ (by positivity)]
  have eq1 : e ≤ q := (pow_le_pow_iff_left₀ e0 q0.le two_ne_zero).1 (by rw [e2, q2]; nlinarith [sq_nonneg ε])
  have qe : q ≤ e + ε :=
    (pow_le_pow_iff_left₀ q0.le (by positivity) two_ne_zero).1 (by rw [q2]; nlinarith [mul_nonneg e0 hε.le])
  have a : (e - ε) * q ≤ e ^ 2 := by
    rcases le_total e ε with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) q0.le]
    · nlinarith [mul_le_mul_of_nonneg_left qe (sub_nonneg.2 h), sq_nonneg ε]
  have b := (neg_abs_le x)
  have d : ρ * e * c ≤ ρ * q * c := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left eq1 hρ.le) c0; linarith
  have g := mul_le_mul_of_nonneg_left a (sq_nonneg ρ)
  rw [← e2]
  nlinarith

theorem tail_step (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t)
    (tT : t ≤ T) (Λ : ℝ) :
    chi Λ (u t) + ∫ x in s..t, x1 Λ (u x) ≤ chi Λ (u s) + ∫ x in s..t, x0 (u x) ^ 2 := by
  have hT : 0 ≤ T := s0.trans (st.trans tT)
  have sub : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc s0 tT
  obtain ⟨S, sS, S0, hS⟩ := major hu hD
  have sI : s ∈ Icc (0:ℝ) T := sub ⟨le_rfl, st⟩
  have tI : t ∈ Icc (0:ℝ) T := sub ⟨st, le_rfl⟩
  have i0 : IntervalIntegrable (fun x => x0 (u x) ^ 2) volume s t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le st]; exact ((x0_cont hT hu hD).mono sub).pow 2
  have i1 : IntervalIntegrable (fun x => x1 Λ (u x)) volume s t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le st]; exact (x1_cont hT hu hD Λ).mono sub
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨C, hC⟩ : ∃ C, C = t - s := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; linarith
  obtain ⟨η, hη⟩ : ∃ η, η = δ / (2 + C) := ⟨_, rfl⟩
  have η0 : 0 < η := by rw [hη]; positivity
  have ηe : η * (2 + C) = δ := by rw [hη]; exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨F, hF⟩ : ∃ F : Finset Mode, ∑' k, S k - η < ∑ k ∈ F, S k :=
    ((tendsto_order.1 sS.hasSum).1 _ (by linarith)).exists
  obtain ⟨F', hF'⟩ : ∃ F' : Finset Mode, F' = F.filter (fun k => ¬ waveSq k ≤ Λ ^ 2) := ⟨_, rfl⟩
  have rpos : ∀ k ∈ F', 0 < rho k := fun k hk => by
    rw [hF'] at hk; exact lt_of_lt_of_le one_pos (rho_ge (high_ne (Finset.mem_filter.1 hk).2))
  have toF : ∀ (f : Field) (w : Mode → ℝ), ∑ k ∈ F, w k * HighSelf.em (highF Λ f) k = ∑ k ∈ F', w k * HighSelf.em f k := by
    intro f w
    rw [hF', Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [em_high]; split_ifs <;> simp_all
  obtain ⟨R, hR⟩ : ∃ R, R = ∑ k ∈ F', rho k := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ k ∈ F', (rho k)⁻¹ := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; exact Finset.sum_nonneg fun k _ => rho_nn k
  have Q0 : 0 ≤ Q := by rw [hQ]; exact Finset.sum_nonneg fun k _ => inv_nonneg.2 (rho_nn k)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = η / (R * C + Q + 1) := ⟨_, rfl⟩
  have D0 : 0 < R * C + Q + 1 := by positivity
  have ε0 : 0 < ε := by rw [hε]; positivity
  have εe : ε * (R * C + Q) ≤ η := by
    have : ε * (R * C + Q + 1) = η := by rw [hε]; exact div_mul_cancel₀ _ D0.ne'
    nlinarith

  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ → ℝ, Φ = fun x => ∑ k ∈ F', Real.sqrt (ε ^ 2 + modeE (u x) k) / rho k := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, b = fun x => ∑ k ∈ F', rho k * HighSelf.em (u x) k := ⟨_, rfl⟩
  have bc : ContinuousOn b (Icc s t) := by
    rw [hb]; exact continuousOn_finsetSum _ fun k _ => continuousOn_const.mul ((em_cont hT hu k).mono sub)
  have ib : IntervalIntegrable b volume s t := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le st]; exact bc
  have Φc : ContinuousOn Φ (Icc s t) := by
    rw [hΦ]
    exact continuousOn_finsetSum _ fun k _ =>
      ((continuousOn_const.add ((modeE_cont hT hu k).mono sub)).sqrt).div_const _
  have main := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le st Φc
    (g' := fun x => ∑ k ∈ F', (-(2 * 1) * (waveSq k * modeE (u x) k) - 2 * transfer (u x) k)
      / (2 * Real.sqrt (ε ^ 2 + modeE (u x) k)) / rho k)
    (φ := fun x => x0 (u x) ^ 2 - b x + ε * R)
    (fun x hx => by
      have xo : x ∈ Ioo (0:ℝ) T := ⟨lt_of_le_of_lt s0 hx.1, lt_of_lt_of_le hx.2 tT⟩
      rw [hΦ]
      refine (HasDerivAt.fun_sum fun k _ => ?_).hasDerivWithinAt
      have d := (modeE_deriv hu hD.div k xo).const_add (ε ^ 2)
      have p : ε ^ 2 + modeE (u x) k ≠ 0 := (add_pos_of_pos_of_nonneg (by positivity) (modeE_nn _ k)).ne'
      exact (d.sqrt p).div_const _)
    ((((x0_cont hT hu hD).mono sub).pow 2).sub bc |>.add continuousOn_const).integrableOn_Icc
    (fun x hx => by
      have xc : x ∈ Icc (0:ℝ) T := sub (Ioo_subset_Icc_self hx)
      have c := cls_along one_pos hu hD xc
      have each : ∀ k ∈ F', (-(2 * 1) * (waveSq k * modeE (u x) k) - 2 * transfer (u x) k)
          / (2 * Real.sqrt (ε ^ 2 + modeE (u x) k)) / rho k
          ≤ cv (u x) k - rho k * HighSelf.em (u x) k + ε * rho k := by
        intro k hk
        rw [← rho_sq]
        exact one_mode (rpos k hk) ε0 (modeE_nn _ k) (cv_nn k) (transfer_cv c.h2 c.div k)
      refine (Finset.sum_le_sum each).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hR]
      have := cv_sum sS (hS x xc) c.mean c.h2 F'
      have e : b x = ∑ k ∈ F', rho k * HighSelf.em (u x) k := by rw [hb]
      rw [e]; linarith)
  have eI : ∫ x in s..t, (x0 (u x) ^ 2 - b x + ε * R)
      = (∫ x in s..t, x0 (u x) ^ 2) - (∫ x in s..t, b x) + ε * R * C := by
    rw [intervalIntegral.integral_add (i0.sub ib) intervalIntegrable_const, intervalIntegral.integral_sub i0 ib,
      intervalIntegral.integral_const, smul_eq_mul, hC]
    ring
  rw [eI] at main

  have A1 : ∫ x in s..t, x1 Λ (u x) ≤ (∫ x in s..t, b x) + η * C := by
    have mono := intervalIntegral.integral_mono_on st i1 (ib.add intervalIntegrable_const) (g := fun x => b x + η)
      fun x hx => by
        have xc := sub hx
        have h := head_le sS (s_x1 (Λ := Λ) sS (hS x xc)) (fun k => (be_high_le k).trans (hS x xc k)) F
        have e : ∑ k ∈ F, be (highF Λ (u x)) k = b x := by rw [hb]; exact toF (u x) rho
        rw [e] at h
        show x1 Λ (u x) ≤ b x + η
        unfold x1; linarith
    rw [intervalIntegral.integral_add ib intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
      ← hC] at mono
    linarith
  have A2 : chi Λ (u t) ≤ Φ t + η := by
    have h := head_le sS (s_chi (Λ := Λ) sS (hS t tI) (mean_along hT hu hD tI))
      (fun k => ((chi_term_le k).trans (em_le_be (mean_along hT hu hD tI) k)).trans (hS t tI k)) F
    have e : ∑ k ∈ F, HighSelf.em (highF Λ (u t)) k / rho k = ∑ k ∈ F', (rho k)⁻¹ * HighSelf.em (u t) k := by
      rw [← toF (u t) fun k => (rho k)⁻¹]
      exact Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
    have l : ∑ k ∈ F', (rho k)⁻¹ * HighSelf.em (u t) k ≤ Φ t := by
      rw [hΦ]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])) (inv_nonneg.2 (rho_nn k))
    rw [e] at h
    unfold chi; linarith
  have A3 : Φ s ≤ chi Λ (u s) + ε * Q := by
    have l : Φ s ≤ ∑ k ∈ F', ((rho k)⁻¹ * HighSelf.em (u s) k + ε * (rho k)⁻¹) := by
      rw [hΦ]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [div_eq_inv_mul]
      have q : Real.sqrt (ε ^ 2 + modeE (u s) k) ≤ HighSelf.em (u s) k + ε := by
        refine Real.sqrt_le_iff.2 ⟨add_nonneg (HighSelf.em_nn _ _) ε0.le, ?_⟩
        nlinarith [HighSelf.em_sq (u s) k, mul_nonneg (HighSelf.em_nn (u s) k) ε0.le]
      have := mul_le_mul_of_nonneg_left q (inv_nonneg.2 (rho_nn k))
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hQ, ← toF (u s) fun k => (rho k)⁻¹] at l
    have h := (s_chi (Λ := Λ) sS (hS s sI) (mean_along hT hu hD sI)).sum_le_tsum F fun k _ => chi_term_nn k
    have e : ∑ k ∈ F, (rho k)⁻¹ * HighSelf.em (highF Λ (u s)) k = ∑ k ∈ F, HighSelf.em (highF Λ (u s)) k / rho k :=
      Finset.sum_congr rfl fun k _ => by rw [div_eq_inv_mul]
    rw [e] at l
    unfold chi; linarith
  nlinarith [main, A1, A2, A3, εe, ηe]

lemma x0_le {f : Field} {S : Mode → ℝ} (c : Cls f) (sS : Summable S) (hS : ∀ k, be f k ≤ S k) (hΛ : 0 ≤ Λ)
    {θ κ D : ℝ} (θ0 : 0 < θ) (θ1 : θ < 1) (hκ : chi Λ f ≤ κ) (hd : Λ ^ 3 / 9 * total f ≤ D) :
    x0 f ^ 2 ≤ D / (1 - θ) + κ / θ * x1 Λ f := by
  have a := (lo_sq c.h2 c.mean hΛ).trans hd
  have b := (yy_sq (Λ := Λ) sS hS c.mean).trans (mul_le_mul_of_nonneg_right hκ x1_nn)
  rw [x0_split (Λ := Λ) sS hS c.mean]
  have p : 0 < 1 - θ := by linarith
  have e : (lo Λ f + yy Λ f) ^ 2 ≤ lo Λ f ^ 2 / (1 - θ) + yy Λ f ^ 2 / θ := by
    have z : lo Λ f ^ 2 / (1 - θ) + yy Λ f ^ 2 / θ - (lo Λ f + yy Λ f) ^ 2
        = (θ * lo Λ f - (1 - θ) * yy Λ f) ^ 2 / (θ * (1 - θ)) := by
      field_simp; ring
    have : 0 ≤ (θ * lo Λ f - (1 - θ) * yy Λ f) ^ 2 / (θ * (1 - θ)) := by positivity
    linarith
  have c1 := div_le_div_of_nonneg_right a p.le
  have c2 := div_le_div_of_nonneg_right b θ0.le
  have c3 : κ * x1 Λ f / θ = κ / θ * x1 Λ f := by ring
  linarith

lemma total_anti (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) {s t : ℝ} (s0 : 0 ≤ s) (st : s ≤ t) (tT : t ≤ T) :
    total (u t) ≤ total (u s) := by
  have y := HighSelf.energy_between one_pos hu hD s0 st tT
  have nn : 0 ≤ ∫ x in s..t, gradSq (u x) := intervalIntegral.integral_nonneg st fun x _ => gradSq_nn _
  linarith

theorem tail_boot (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) {s : ℝ} (s0 : 0 ≤ s) (sT : s ≤ T) (hΛ : 0 ≤ Λ)
    {θ θ1 D : ℝ} (θ0 : 0 < θ) (hθ : θ < 1) (hd : Λ ^ 3 / 9 * total (u s) ≤ D) (D0 : 0 ≤ D)
    (h1 : chi Λ (u s) + D / (1 - θ) * (T - s) ≤ θ1) (h2 : θ1 < θ) :
    ∀ t ∈ Icc s T, chi Λ (u t) ≤ θ1 ∧ (1 - θ1 / θ) * ∫ x in s..t, x1 Λ (u x) ≤ θ1 := by
  have hT : 0 ≤ T := s0.trans sT
  have sub : Icc s T ⊆ Icc (0:ℝ) T := Icc_subset_Icc s0 le_rfl
  obtain ⟨S, sS, _, hS⟩ := major hu hD
  have p : 0 < 1 - θ := by linarith
  have De : 0 ≤ D / (1 - θ) := div_nonneg D0 p.le
  have low : ∀ x ∈ Icc s T, Λ ^ 3 / 9 * total (u x) ≤ D := fun x hx =>
    (mul_le_mul_of_nonneg_left (total_anti hu hD s0 hx.1 hx.2) (by positivity)).trans hd

  have run : ∀ (κ : ℝ) (t : ℝ), t ∈ Icc s T → (∀ x ∈ Ioo s t, chi Λ (u x) ≤ κ) →
      chi Λ (u t) + (1 - κ / θ) * ∫ x in s..t, x1 Λ (u x) ≤ θ1 := by
    intro κ t ht hκ
    have st := ht.1
    have sb : Icc s t ⊆ Icc (0:ℝ) T := Icc_subset_Icc s0 ht.2
    have i0 : IntervalIntegrable (fun x => x0 (u x) ^ 2) volume s t := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le st]; exact ((x0_cont hT hu hD).mono sb).pow 2
    have i1 : IntervalIntegrable (fun x => x1 Λ (u x)) volume s t := by
      apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le st]; exact (x1_cont hT hu hD Λ).mono sb
    have b := tail_step hu hD s0 st ht.2 Λ
    have mono := intervalIntegral.integral_mono_on_of_le_Ioo st i0
      (intervalIntegrable_const.add (i1.const_mul (κ / θ))) (g := fun x => D / (1 - θ) + κ / θ * x1 Λ (u x))
      fun x hx => by
        have xc : x ∈ Icc (0:ℝ) T := sb (Ioo_subset_Icc_self hx)
        exact x0_le (cls_along one_pos hu hD xc) sS (hS x xc) hΛ θ0 hθ (hκ x hx)
          (low x ⟨hx.1.le, hx.2.le.trans ht.2⟩)
    rw [intervalIntegral.integral_add intervalIntegrable_const (i1.const_mul _), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul] at mono
    have m2 := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 s) De
    nlinarith
  have below : ∀ t ∈ Icc s T, chi Λ (u t) < θ := by
    by_contra hcon
    obtain ⟨t', ht', big'⟩ : ∃ t' ∈ Icc s T, ¬ chi Λ (u t') < θ := by
      by_contra none
      exact hcon fun t ht => by_contra fun c => none ⟨t, ht, c⟩
    have big := not_lt.1 big'
    obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = Icc s T ∩ (fun x => chi Λ (u x)) ⁻¹' Ici θ := ⟨_, rfl⟩
    have cl : IsClosed Z := by
      rw [hZ]; exact ((chi_cont hT hu hD Λ).mono sub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have cp : IsCompact Z := isCompact_Icc.of_isClosed_subset cl (by rw [hZ]; exact inter_subset_left)
    obtain ⟨a, ha, least⟩ := cp.exists_isLeast ⟨t', by rw [hZ]; exact ⟨ht', big⟩⟩
    rw [hZ] at ha
    have r := run θ a ha.1 fun x hx => by
      by_contra c
      have xZ : x ∈ Z := by rw [hZ]; exact ⟨⟨hx.1.le, hx.2.le.trans ha.1.2⟩, (not_le.1 c).le⟩
      exact absurd (least xZ) (not_le.2 hx.2)
    rw [div_self θ0.ne', sub_self, zero_mul, add_zero] at r
    have : θ ≤ chi Λ (u a) := ha.2
    linarith
  have le1 : ∀ t ∈ Icc s T, chi Λ (u t) ≤ θ1 := by
    intro t ht
    have r := run θ t ht fun x hx => (below x ⟨hx.1.le, hx.2.le.trans ht.2⟩).le
    rwa [div_self θ0.ne', sub_self, zero_mul, add_zero] at r
  intro t ht
  refine ⟨le1 t ht, ?_⟩
  have r := run θ1 t ht fun x hx => le1 x ⟨hx.1.le, hx.2.le.trans ht.2⟩
  linarith [chi_nn (f := u t) (Λ := Λ)]

lemma log_growth (hu : MildSolution 2 1 T u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {s : ℝ} (s0 : 0 ≤ s) (sT : s ≤ T) :
    Real.log (gradSq (u T)) - Real.log (gradSq (u s)) ≤ 2 * ∫ x in s..T, xt (u x) := by
  have hT : 0 ≤ T := s0.trans sT
  have sub : Icc s T ⊆ Icc (0:ℝ) T := Icc_subset_Icc s0 le_rfl
  obtain ⟨S, sS, _, hS⟩ := major hu hD
  have pos : ∀ r ∈ Icc s T, 0 < gradSq (u r) := fun r hr => grad_pos_along one_pos hu hD h0 (sub hr)
  have r := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le sT
    (g := fun x => Real.log (gradSq (u x)))
    (g' := fun x => (2 * stretching (u x) - 2 * 1 * lapSq (u x)) / gradSq (u x))
    (φ := fun x => 2 * xt (u x))
    (((gradSq_cont hu).mono sub).log fun x hx => (pos x hx).ne')
    (fun x hx => ((gradSq_deriv one_pos hu hD ⟨lt_of_le_of_lt s0 hx.1, hx.2⟩).log
      (pos x (Ioo_subset_Icc_self hx)).ne').hasDerivWithinAt)
    ((continuousOn_const.mul ((xt_cont hT hu hD).mono sub)).integrableOn_Icc)
    (fun x hx => by
      have xc := sub (Ioo_subset_Icc_self hx)
      have c := cls_along one_pos hu hD xc
      rw [div_le_iff₀ (pos x (Ioo_subset_Icc_self hx))]
      have a := (le_abs_self _).trans (stretch_le sS (hS x xc) c.mean c.h2)
      have L0 : 0 ≤ lapSq (u x) := tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (modeE_nn _ k)
      nlinarith)
  rwa [intervalIntegral.integral_const_mul] at r

theorem tail_floor (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    {s : ℝ} (s0 : 0 ≤ s) (sT : s < Tstar.toReal) (hΛ : 0 ≤ Λ) (hc : chi Λ (u s) < 1) :
    9 / 4 * (1 - chi Λ (u s)) ^ 2 ≤ Λ ^ 3 * total (u s) * (Tstar.toReal - s) := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨c, hcd⟩ : ∃ c, c = chi Λ (u s) := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Tstar.toReal - s := ⟨_, rfl⟩
  obtain ⟨D, hDd⟩ : ∃ D, D = Λ ^ 3 / 9 * total (u s) := ⟨_, rfl⟩
  rw [← hcd] at hcon hc
  rw [← hτ] at hcon
  have τ0 : 0 < τ := by rw [hτ]; linarith
  have c0 : 0 ≤ c := by rw [hcd]; exact chi_nn
  have D0 : 0 ≤ D := by rw [hDd]; exact mul_nonneg (by positivity) (HighSelf.total_nn _)
  have Dτ : D * τ < (1 - c) ^ 2 / 4 := by rw [hDd]; nlinarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (1 + c) / 2 := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; linarith
  have θ1 : θ < 1 := by rw [hθ]; linarith
  have p : 0 < 1 - θ := by linarith
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c + D / (1 - θ) * τ := ⟨_, rfl⟩
  have κθ : κ < θ := by
    have : D / (1 - θ) * τ < θ - c := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ p]
      have : (θ - c) * (1 - θ) = (1 - c) ^ 2 / 4 := by rw [hθ]; ring
      rw [this]; exact Dτ
    linarith
  have κ0 : 0 ≤ κ := by rw [hκ]; have := div_nonneg D0 p.le; positivity
  have q : 0 < 1 - κ / θ := by
    have : κ / θ < 1 := (div_lt_one θ0).2 κθ
    linarith
  obtain ⟨V, hV⟩ : ∃ V, V = Λ * Real.sqrt D * τ + κ / (1 - κ / θ) := ⟨_, rfl⟩
  obtain ⟨T, sT', TT, big, hu, -⟩ := Jacobs.Geometry.Price.later_level hD h0 hmax htop s0 sT
    (Real.exp (Real.log (gradSq (u s)) + 2 * V))
  have hT : 0 ≤ T := s0.trans sT'
  have Tτ : T - s ≤ τ := by rw [hτ]; linarith
  have De : 0 ≤ D / (1 - θ) := div_nonneg D0 p.le
  have boot := tail_boot hu hD s0 sT' hΛ (θ := θ) (θ1 := κ) (D := D) θ0 θ1 (by rw [hDd]) D0
    (by rw [hκ, ← hcd]; have := mul_le_mul_of_nonneg_left Tτ De; linarith) κθ T ⟨sT', le_rfl⟩
  have sub : Icc s T ⊆ Icc (0:ℝ) T := Icc_subset_Icc s0 le_rfl
  obtain ⟨S, sS, _, hS⟩ := major hu hD
  have i1 : IntervalIntegrable (fun x => x1 Λ (u x)) volume s T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le sT']; exact (x1_cont hT hu hD Λ).mono sub
  have it : IntervalIntegrable (fun x => xt (u x)) volume s T := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le sT']; exact (xt_cont hT hu hD).mono sub
  have mono := intervalIntegral.integral_mono_on sT' it (intervalIntegrable_const.add i1)
    (g := fun x => Λ * Real.sqrt D + x1 Λ (u x)) fun x hx => by
      have xc := sub hx
      have cl := cls_along one_pos hu hD xc
      have a := xt_split (Λ := Λ) sS (hS x xc) hΛ
      have l : lo Λ (u x) ≤ Real.sqrt D := by
        refine Real.le_sqrt_of_sq_le ((lo_sq cl.h2 cl.mean hΛ).trans ?_)
        rw [hDd]
        exact mul_le_mul_of_nonneg_left (total_anti hu hD s0 hx.1 hx.2) (by positivity)
      have := mul_le_mul_of_nonneg_left l hΛ
      show xt (u x) ≤ _
      linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const i1, intervalIntegral.integral_const, smul_eq_mul] at mono
  have X : ∫ x in s..T, x1 Λ (u x) ≤ κ / (1 - κ / θ) := by
    rw [le_div_iff₀ q]; linarith [boot.2]
  have Y : (T - s) * (Λ * Real.sqrt D) ≤ Λ * Real.sqrt D * τ := by
    have := mul_le_mul_of_nonneg_right Tτ (mul_nonneg hΛ (Real.sqrt_nonneg D)); linarith
  have g := log_growth hu hD h0 s0 sT'
  have G0 := grad_pos_along one_pos hu hD h0 (t := T) ⟨hT, le_rfl⟩
  have lb := (Real.lt_log_iff_exp_lt G0).2 big
  rw [hV] at lb
  linarith

theorem tail_energy_floor (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    {s d : ℝ} (s0 : 0 ≤ s) (sT : s < Tstar.toReal) (hΛ : 0 ≤ Λ) (d0 : 0 ≤ d) (d1 : d ≤ 1)
    (hd : Λ ^ 3 * total (u s) * (Tstar.toReal - s) < 9 / 4 * (1 - d) ^ 2) :
    d < chi Λ (u s) ∧ 4 * π ^ 2 * d ^ 4 ≤ total (highF Λ (u s)) * gradSq (highF Λ (u s)) := by
  have a : d < chi Λ (u s) := by
    by_contra c
    rw [not_lt] at c
    have d1' : d < 1 := by
      rcases lt_or_eq_of_le d1 with h | h
      · exact h
      · rw [h] at hd
        have : 0 ≤ Λ ^ 3 * total (u s) * (Tstar.toReal - s) :=
          mul_nonneg (mul_nonneg (by positivity) (HighSelf.total_nn _)) (by linarith)
        norm_num at hd; linarith
    have f := tail_floor hD h0 hmax htop s0 sT hΛ (lt_of_le_of_lt c d1')
    have g := pow_le_pow_left₀ (by linarith : 0 ≤ 1 - d) (by linarith : 1 - d ≤ 1 - chi Λ (u s)) 2
    linarith
  obtain ⟨T, sT', TT, -, hu, -⟩ := Jacobs.Geometry.Price.later_level hD h0 hmax htop s0 sT 0
  have c := cls_along one_pos hu hD (t := s) ⟨s0, sT'⟩
  refine ⟨a, le_trans ?_ (chi_four (Λ := Λ) c.h2)⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d0 a.le 4) (by positivity)

lemma last_crossing (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    {K : ℝ} (hK : gradSq (u 0) ≤ K) :
    ∃ a, 0 ≤ a ∧ a < Tstar.toReal ∧ gradSq (u a) = K ∧ ∀ x, a ≤ x → x < Tstar.toReal → K ≤ gradSq (u x) := by
  obtain ⟨t₀, t0, tT, up⟩ := lifespan_grad_top hD h0 hmax htop K
  have hu : MildSolution 2 1 t₀ u₀ u := hmax.mild _ t0 ((ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tT)
  have gc := gradSq_cont hu
  obtain ⟨Z, hZ⟩ : ∃ Z : Set ℝ, Z = Icc 0 t₀ ∩ (fun x => gradSq (u x)) ⁻¹' Iic K := ⟨_, rfl⟩
  have cl : IsClosed Z := by rw [hZ]; exact gc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have cp : IsCompact Z := isCompact_Icc.of_isClosed_subset cl (by rw [hZ]; exact inter_subset_left)
  obtain ⟨a, ha, great⟩ := cp.exists_isGreatest ⟨0, by rw [hZ]; exact ⟨⟨le_rfl, t0⟩, hK⟩⟩
  rw [hZ] at ha
  have aT : a < Tstar.toReal := lt_of_le_of_lt ha.1.2 tT
  have after : ∀ x, a < x → x < Tstar.toReal → K < gradSq (u x) := by
    intro x ax xT
    rcases le_total t₀ x with h | h
    · exact up x h xT
    · by_contra c
      have xZ : x ∈ Z := by rw [hZ]; exact ⟨⟨ha.1.1.trans ax.le, h⟩, not_lt.1 c⟩
      exact absurd (great xZ) (not_le.2 ax)
  have e : gradSq (u a) = K := by
    refine le_antisymm ha.2 ?_
    by_contra c
    rw [not_le] at c
    have iv := intermediate_value_Icc ha.1.2 (gc.mono (Icc_subset_Icc ha.1.1 le_rfl))
      (show K ∈ Icc (gradSq (u a)) (gradSq (u t₀)) from ⟨c.le, (up t₀ le_rfl tT).le⟩)
    obtain ⟨x, hx, ex⟩ := iv
    have ex' : gradSq (u x) = K := ex
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h] at ex'; linarith
    · have := after x h (lt_of_le_of_lt hx.2 tT); linarith
  refine ⟨a, ha.1.1, aT, e, fun x ax xT => ?_⟩
  rcases eq_or_lt_of_le ax with h | h
  · rw [← h, e]
  · exact (after x h xT).le

lemma life_left (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    {a r g M : ℝ} (a0 : 0 ≤ a) (aT : a < Tstar.toReal) (hr : 0 < r) (hg : 0 < g) (hM : total (u a) * g ≤ M)
    (low : ∀ x, a ≤ x → x < Tstar.toReal → r * g ≤ gradSq (u x)) :
    2 * r * g ^ 2 * (Tstar.toReal - a) ≤ M := by
  by_contra c
  rw [not_le] at c
  have p : 0 < 2 * r * g ^ 2 := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = M / (2 * r * g ^ 2) := ⟨_, rfl⟩
  have ye : 2 * r * g ^ 2 * y = M := by rw [hy]; exact mul_div_cancel₀ _ p.ne'
  have M0 : 0 ≤ M := (mul_nonneg (HighSelf.total_nn _) hg.le).trans hM
  have y0 : 0 ≤ y := by rw [hy]; positivity
  have yT : y < Tstar.toReal - a := by
    by_contra d
    have := mul_le_mul_of_nonneg_left (not_lt.1 d) p.le; linarith
  obtain ⟨T, hTd⟩ : ∃ T, T = (a + y + Tstar.toReal) / 2 := ⟨_, rfl⟩
  have T1 : a + y < T := by rw [hTd]; linarith
  have T2 : T < Tstar.toReal := by rw [hTd]; linarith
  have aT' : a ≤ T := by linarith
  have T0 : 0 ≤ T := a0.trans aT'
  have hu : MildSolution 2 1 T u₀ u := hmax.mild _ T0 ((ENNReal.ofReal_lt_iff_lt_toReal T0 htop).2 T2)
  have d := HighSelf.duration_le hu hD (M := r * M) (g := r * g) a0 aT' le_rfl (mul_pos hr hg).le
    (by nlinarith [mul_le_mul_of_nonneg_left hM hr.le]) fun x hx => low x hx.1 (lt_of_le_of_lt hx.2 T2)
  have d' : 2 * r * g ^ 2 * (T - a) ≤ M := by
    have : (2 * r * g ^ 2 * (T - a)) * r ≤ M * r := by nlinarith
    exact le_of_mul_le_mul_right this hr
  have := mul_lt_mul_of_pos_left (show y < T - a by linarith) p
  linarith

theorem late_doublings (hD : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    {g M r : ℝ} (hg : 0 < g) (e0 : gradSq (u 0) = g) (hM : total (u 0) * g ≤ M) (hr : 1 ≤ r) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b < Tstar.toReal ∧ gradSq (u a) = r * g ∧ gradSq (u b) = 2 * (r * g) ∧
      (∀ x, a ≤ x → x < Tstar.toReal → r * g ≤ gradSq (u x)) ∧
      (∀ L : ℝ, 0 ≤ L →
        r * g / 2 * (1 - 4 / 3 * Real.sqrt (L ^ 5 * M ^ 3) / r - 1 / 3 * Real.sqrt (L ^ 9 * M ^ 5) / r ^ 2)
          ≤ ∫ t in a..b, (stretching (highF (L * g) (u t)) - lapSq (u t))) ∧
      (∀ L : ℝ, 0 ≤ L → ∀ x, a ≤ x → x < Tstar.toReal → chi (L * g) (u x) < 1 →
        9 / 4 * (1 - chi (L * g) (u x)) ^ 2 ≤ L ^ 3 * M ^ 2 / (2 * r)) := by
  have r0 : 0 < r := lt_of_lt_of_le one_pos hr
  have rg : 0 < r * g := mul_pos r0 hg
  obtain ⟨a, a0, aT, ea, la⟩ := last_crossing hD h0 hmax htop (K := r * g) (by rw [e0]; nlinarith)
  obtain ⟨b, b0, bT, eb, lb⟩ := last_crossing hD h0 hmax htop (K := 2 * (r * g)) (by rw [e0]; nlinarith)
  have ab : a < b := by
    by_contra c
    have := lb a (not_lt.1 c) aT
    rw [ea] at this; linarith
  have hu : MildSolution 2 1 b u₀ u := hmax.mild _ b0 ((ENNReal.ofReal_lt_iff_lt_toReal b0 htop).2 bT)
  have Ea : total (u a) * g ≤ M :=
    (mul_le_mul_of_nonneg_right (total_anti hu hD le_rfl a0 ab.le) hg.le).trans hM
  refine ⟨a, b, a0, ab, bT, ea, eb, la, fun L hL => ?_, fun L hL x ax xT cx => ?_⟩
  · exact Records.doubling_needs_high_self hu hD a0 ab.le le_rfl hg r0 hL ea eb
      (fun t ht => la t ht.1 (lt_of_le_of_lt ht.2 bT)) Ea
  · have x0' : 0 ≤ x := a0.trans ax
    have hx : MildSolution 2 1 x u₀ u := hmax.mild _ x0' ((ENNReal.ofReal_lt_iff_lt_toReal x0' htop).2 xT)
    have f := tail_floor hD h0 hmax htop x0' xT (mul_nonneg hL hg.le) cx
    refine f.trans ?_
    have Ex : total (u x) * g ≤ M :=
      (mul_le_mul_of_nonneg_right (total_anti hx hD le_rfl x0' le_rfl) hg.le).trans hM
    have l := life_left hD h0 hmax htop x0' xT r0 hg Ex fun y hy yT => la y (ax.trans hy) yT
    have M0 : 0 ≤ M := (mul_nonneg (HighSelf.total_nn _) hg.le).trans hM
    rw [le_div_iff₀ (by positivity)]
    have τ0 : 0 ≤ Tstar.toReal - x := by linarith
    have s1 := mul_le_mul Ex l (by positivity) M0
    have L3 : 0 ≤ L ^ 3 := by positivity
    have s2 := mul_le_mul_of_nonneg_left s1 L3
    nlinarith [s2]

#print axioms tail_step
#print axioms tail_boot
#print axioms tail_floor
#print axioms tail_energy_floor
#print axioms last_crossing
#print axioms late_doublings

end Jacobs.Geometry.Climb
