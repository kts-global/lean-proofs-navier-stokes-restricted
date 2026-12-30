import E37P58_Split_v1
import E37P28_Moments_v3
import E37P30_Wiener_v1
import E37P53_Discarded_v1

set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open Jacobs.Geometry.Duration (Planar pj sol_planar mild_pj)
open Jacobs.Geometry.Near (wp)
open Jacobs.Geometry.Discarded (yv sv)
open Jacobs.Geometry.Fluct
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Supply

variable {T : ℝ} {a : Field} {u : ℝ → Field}

lemma good_along (D : Data a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : Good (u t) :=
  ⟨Jacobs.Geometry.Moments.inHs_along one_pos hu D 4 ht,
    OpenObligations.Torus.Tao.divFreePreserved_holds 2 1 T a u hu D.div t ht,
    OpenObligations.Torus.Tao.realPreserved_holds 2 1 T a u (by norm_num) one_pos hu D.real t ht,
    mean_zero_along hu D.mean ht⟩

lemma dE (D : Data a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => total (u s)) (-(2 * gradSq (u t))) (Icc 0 T) t :=
  (Jacobs.Geometry.Moments.balances one_pos hu D ht).1.congr_deriv (by ring)

lemma dG (D : Data a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => gradSq (u s)) (2 * stretching (u t) - 2 * lapSq (u t)) (Icc 0 T) t :=
  (Jacobs.Geometry.Moments.balances one_pos hu D ht).2.1.congr_deriv (by ring)

lemma total_nn (f : Field) : 0 ≤ total f :=
  tsum_nonneg fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma gradSq_nn (f : Field) : 0 ≤ gradSq f := Jacobs.Geometry.Near.gradSq_nonneg' f

theorem fluct_rate (j : Fin 3) (D : Data a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => gradSq (u s)) (2 * stretching (u t) - 2 * lapSq (u t)) (Icc 0 T) t
    ∧ 2 * stretching (u t) - 2 * lapSq (u t)
        ≤ 2 * stretching (fl j (u t)) - lapSq (u t) + 5 * gradSq (mn j (u t)) * gradSq (u t) := by
  refine ⟨dG D hu ht, ?_⟩
  have G := good_along D hu ht
  have h := stretching_minus_fluct j G
  have g0 : 0 ≤ gradSq (u t) := gradSq_nn _
  have m0 : 0 ≤ gradSq (mn j (u t)) := gradSq_nn _
  have l0 : 0 ≤ lapSq (u t) := Jacobs.Geometry.Near.lapSq_nonneg' _
  have s : (2 * (stretching (u t) - stretching (fl j (u t)))) ^ 2
      ≤ (lapSq (u t) + 5 * gradSq (mn j (u t)) * gradSq (u t)) ^ 2 := by
    nlinarith [sq_nonneg (lapSq (u t) - 5 * gradSq (mn j (u t)) * gradSq (u t))]
  have := abs_le_of_sq_le_sq s (add_nonneg l0 (mul_nonneg (mul_nonneg (by norm_num) m0) g0))
  have := (le_abs_self _).trans this
  linarith

theorem fluct_control (j : Fin 3) (D : Data a) (hu : MildSolution 2 1 T a u) (hT : 0 ≤ T) (b : ℝ → ℝ)
    (cb : ContinuousOn b (Icc 0 T))
    (hb : ∀ s ∈ Icc (0:ℝ) T, 2 * stretching (fl j (u s)) ≤ lapSq (u s) + b s * gradSq (u s))
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    gradSq (u t) ≤ gradSq a * Real.exp (5 / 2 * total a + ∫ s in (0:ℝ)..t, b s) := by
  set G : ℝ → ℝ := fun s => gradSq (u s) with hG
  set c : ℝ → ℝ := fun s => 5 * G s + b s with hc
  have cG : ContinuousOn G (Icc 0 T) := fun s hs => (dG D hu hs).continuousWithinAt
  have cc : ContinuousOn c (Icc 0 T) := (continuousOn_const.mul cG).add cb
  have ii : ∀ s ∈ Icc (0:ℝ) T, IntervalIntegrable c volume 0 s := fun s hs =>
    (cc.mono (Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
  set I : ℝ → ℝ := fun s => ∫ r in (0:ℝ)..s, c r with hI
  have cI : ContinuousOn I (Icc 0 T) := by
    have := intervalIntegral.continuousOn_primitive_interval' (ii T (right_mem_Icc.2 hT)) (left_mem_uIcc)
    rwa [uIcc_of_le hT] at this
  have anti : AntitoneOn (fun s => G s * Real.exp (-(I s))) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun s => (2 * stretching (u s) - 2 * lapSq (u s)) * Real.exp (-(I s))
        + G s * (Real.exp (-(I s)) * (-(c s))))
      (cG.mul (cI.neg.rexp)) (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      have hs' : s ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hs
      have nb : Icc (0:ℝ) T ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
      have d1 : HasDerivAt G (2 * stretching (u s) - 2 * lapSq (u s)) s := (dG D hu hs').hasDerivAt nb
      have d2 : HasDerivAt I (c s) s := by
        refine intervalIntegral.integral_hasDerivAt_right (ii s hs') ?_ (cc.continuousAt nb)
        exact (cc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
      exact (d1.mul (d2.neg.exp)).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs' : s ∈ Icc (0:ℝ) T := Ioo_subset_Icc_self hs
      have r := (fluct_rate j D hu hs').2
      have h := hb s hs'
      have G0 : 0 ≤ G s := gradSq_nn _
      have gm : gradSq (mn j (u s)) ≤ G s := by
        have := Jacobs.Geometry.Fluct.grad_split j (good_along D hu hs')
        have := gradSq_nn (fl j (u s))
        simp only [hG]; linarith
      have key : 2 * stretching (u s) - 2 * lapSq (u s) - G s * c s ≤ 0 := by
        have q : 5 * gradSq (mn j (u s)) * G s ≤ 5 * G s * G s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gm (by norm_num)) G0
        simp only [hc, hG] at r h q ⊢
        nlinarith
      have e : (2 * stretching (u s) - 2 * lapSq (u s)) * Real.exp (-(I s))
          + G s * (Real.exp (-(I s)) * (-(c s)))
          = (2 * stretching (u s) - 2 * lapSq (u s) - G s * c s) * Real.exp (-(I s)) := by ring
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg key (Real.exp_pos _).le
  have z : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
  have m := anti z ht ht.1
  have I0 : I 0 = 0 := by simp [hI]
  have G0 : G 0 = gradSq a := by simp only [hG, hu.initial]
  simp only [I0, G0, neg_zero, Real.exp_zero, mul_one] at m
  have m' : G t ≤ gradSq a * Real.exp (I t) := by
    have := mul_le_mul_of_nonneg_right m (Real.exp_pos (I t)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
  have iG : IntervalIntegrable G volume 0 t :=
    (cG.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have ib : IntervalIntegrable b volume 0 t :=
    (cb.mono (Icc_subset_Icc le_rfl ht.2)).intervalIntegrable_of_Icc ht.1
  have energy : ∫ s in (0:ℝ)..t, G s ≤ total a / 2 := by
    have ftc : ∫ s in (0:ℝ)..t, -(2 * G s) = total (u t) - total (u 0) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (f := fun s => total (u s))
        (f' := fun s => -(2 * G s)) ?_ (fun s hs => ?_) ((iG.const_mul 2).neg)
      · exact fun s hs => ((dE D hu ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt).mono (Icc_subset_Icc le_rfl ht.2)
      · have hs' : s ∈ Icc (0:ℝ) T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        exact (dE D hu hs').hasDerivAt (Icc_mem_nhds hs.1 (lt_of_lt_of_le hs.2 ht.2))
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hu.initial] at ftc
    have := total_nn (u t)
    linarith
  have split : I t = 5 * (∫ s in (0:ℝ)..t, G s) + ∫ s in (0:ℝ)..t, b s := by
    simp only [hI, hc]
    rw [intervalIntegral.integral_add (iG.const_mul 5) ib, intervalIntegral.integral_const_mul]
  refine m'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gradSq_nn _))
  rw [split]; linarith

theorem singular_must_pay (j : Fin 3) (D : Data a) {Tstar : ENNReal} (hmax : IsMaximalMild 2 1 a Tstar u)
    (htop : Tstar ≠ ⊤) (b : ℝ → ℝ) (cb : ContinuousOn b (Ico 0 Tstar.toReal))
    (hb : ∀ s, 0 ≤ s → s < Tstar.toReal → 2 * stretching (fl j (u s)) ≤ lapSq (u s) + b s * gradSq (u s))
    (K : ℝ) : ∃ t, 0 ≤ t ∧ t < Tstar.toReal ∧ K < ∫ s in (0:ℝ)..t, b s := by
  by_contra hc
  push Not at hc
  refine Jacobs.Geometry.Continuation.grad_unbounded one_pos D.smooth D.div D.real hmax htop
    (gradSq a * Real.exp (5 / 2 * total a + K)) fun t t0 tT => ?_
  have hlt : ENNReal.ofReal t < Tstar := (ENNReal.ofReal_lt_iff_lt_toReal t0 htop).2 tT
  have hu := hmax.mild t t0 hlt
  have h := fluct_control j D hu t0 b (cb.mono fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 tT⟩)
    (fun s hs => hb s hs.1 (lt_of_le_of_lt hs.2 tT)) ⟨t0, le_rfl⟩
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gradSq_nn _))
  have := hc t t0 tT
  linarith

lemma planar_along (D : Data a) (pl : Planar a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    Planar (u t) := sol_planar (by norm_num : (3:ℝ) / 2 < 2) one_pos hu pl t ht

theorem gh_deriv (D : Data a) (pl : Planar a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    HasDerivWithinAt (fun s => gradSq (pj (u s))) (-(2 * lapSq (pj (u t)))) (Icc 0 T) t := by
  have hp : MildSolution 2 1 T (pj a) (fun s => pj (u s)) :=
    mild_pj (by norm_num) hu (sol_planar (by norm_num : (3:ℝ) / 2 < 2) one_pos hu pl)
  have h := dG (Jacobs.Geometry.Near.data_pj D pl) hp ht
  have z : stretching (pj (u t)) = 0 := Jacobs.Geometry.Near.stretch_2D (planar_along D pl hu ht)
  exact h.congr_deriv (by rw [z]; ring)

theorem gh_decay (D : Data a) (pl : Planar a) (hu : MildSolution 2 1 T a u) {t0 t : ℝ} (h0 : 0 ≤ t0)
    (h01 : t0 ≤ t) (hT : t ≤ T) :
    gradSq (pj (u t)) ≤ gradSq (pj (u t0)) * Real.exp (-(8 * π ^ 2 * (t - t0))) := by
  set F : ℝ → ℝ := fun s => gradSq (pj (u s)) * Real.exp (8 * π ^ 2 * s) with hF
  have anti : AntitoneOn F (Icc 0 T) := by
    have cG : ContinuousOn (fun s => gradSq (pj (u s))) (Icc 0 T) := fun s hs => (gh_deriv D pl hu hs).continuousWithinAt
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (f' := fun s => -(2 * lapSq (pj (u s))) * Real.exp (8 * π ^ 2 * s)
        + gradSq (pj (u s)) * (Real.exp (8 * π ^ 2 * s) * (8 * π ^ 2)))
      (cG.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (fun s hs => ?_) (fun s hs => ?_)
    · rw [interior_Icc] at hs
      have d1 := (gh_deriv D pl hu (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
      have d2 : HasDerivAt (fun r => Real.exp (8 * π ^ 2 * r)) (Real.exp (8 * π ^ 2 * s) * (8 * π ^ 2)) s := by
        have := ((hasDerivAt_id s).const_mul (8 * π ^ 2)).exp
        simpa using this
      exact (d1.mul d2).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have G := good_along D hu (Ioo_subset_Icc_self hs)
      have P := good_pj G (planar_along D pl hu (Ioo_subset_Icc_self hs))
      have p := grad_le_lap (i2 P)
      have e : -(2 * lapSq (pj (u s))) * Real.exp (8 * π ^ 2 * s)
          + gradSq (pj (u s)) * (Real.exp (8 * π ^ 2 * s) * (8 * π ^ 2))
          = -(2 * (lapSq (pj (u s)) - 4 * π ^ 2 * gradSq (pj (u s)))) * Real.exp (8 * π ^ 2 * s) := by ring
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
  have m := anti (a := t0) ⟨h0, h01.trans hT⟩ (b := t) ⟨h0.trans h01, hT⟩ h01
  simp only [hF] at m
  have e1 : Real.exp (8 * π ^ 2 * t) * Real.exp (-(8 * π ^ 2 * t)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have e2 : Real.exp (8 * π ^ 2 * t0) * Real.exp (-(8 * π ^ 2 * t)) = Real.exp (-(8 * π ^ 2 * (t - t0))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc gradSq (pj (u t))
      = gradSq (pj (u t)) * (Real.exp (8 * π ^ 2 * t) * Real.exp (-(8 * π ^ 2 * t))) := by rw [e1, mul_one]
    _ = (gradSq (pj (u t)) * Real.exp (8 * π ^ 2 * t)) * Real.exp (-(8 * π ^ 2 * t)) := by ring
    _ ≤ (gradSq (pj (u t0)) * Real.exp (8 * π ^ 2 * t0)) * Real.exp (-(8 * π ^ 2 * t)) :=
        mul_le_mul_of_nonneg_right m (Real.exp_pos _).le
    _ = gradSq (pj (u t0)) * Real.exp (-(8 * π ^ 2 * (t - t0))) := by
        rw [mul_assoc (gradSq (pj (u t0))), e2]

theorem restriction (D : Data a) (pl : Planar a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    stretching (u t) ^ 2 ≤ 5 / 8 * gradSq (pj (u t)) * gradSq (u t) * lapSq (u t) := by
  have G := good_along D hu ht
  have p := planar_along D pl hu ht
  refine (planar_interp G p).trans ?_
  have gs := Jacobs.Geometry.Near.grad_split (i2 G)
  have ls := Jacobs.Geometry.Near.lap_split (i2 G)
  have a1 := gradSq_nn (pj (u t))
  have a2 := gradSq_nn (wp (u t))
  have a3 := Jacobs.Geometry.Near.lapSq_nonneg' (wp (u t))
  have a4 := Jacobs.Geometry.Near.lapSq_nonneg' (pj (u t))
  have c1 : gradSq (wp (u t)) ≤ gradSq (u t) := by linarith
  have c2 : lapSq (wp (u t)) ≤ lapSq (u t) := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left c1 (by positivity)) c2 a3
    (mul_nonneg (by positivity) (gradSq_nn _))

lemma poinc {f : Field} (G : Good f) : 4 * π ^ 2 * total f ≤ gradSq f := by
  have sm : Summable fun k => modeE f k := summable_modeE (i2 G)
  unfold total gradSq
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (sm.mul_left _) (summable_grad (i2 G))
  by_cases hk : k = 0
  · subst hk; simp [modeE, G.z]
  · have h1 : (1:ℝ) ≤ modeSq k := by
      have : k 0 ≠ 0 ∨ k 1 ≠ 0 ∨ k 2 ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hk (funext fun i => by fin_cases i <;> simp [hc.1, hc.2.1, hc.2.2])
      have z : (1:ℤ) ≤ k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 := by
        have q : ∀ n : ℤ, n ≠ 0 → 1 ≤ n ^ 2 := fun n hn => by
          have := Int.one_le_abs hn
          nlinarith [sq_abs n]
        rcases this with h | h | h <;> nlinarith [q _ h, sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
      have z' : (1:ℝ) ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 + (k 2 : ℝ) ^ 2 := by exact_mod_cast z
      simpa [modeSq, Fin.sum_univ_three] using z'
    refine mul_le_mul_of_nonneg_right ?_ (modeE_nn f k)
    unfold waveSq
    nlinarith [sq_nonneg π]

lemma G_pos (D : Data a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (e : 0 < total (u t)) :
    0 < gradSq (u t) := by
  have := poinc (good_along D hu ht)
  have := Real.pi_pos
  nlinarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos Real.pi_pos 2)) e]

theorem restriction_ys (D : Data a) (pl : Planar a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (e : 0 < total (u t)) :
    gradSq (u t) / total (u t) * sv (u t) ^ 2 ≤ 5 / 8 * (yv (u t) + 1) * gradSq (pj (u t)) := by
  have g := G_pos D hu ht e
  have r := restriction D pl hu ht
  have lhs : gradSq (u t) / total (u t) * sv (u t) ^ 2
      = total (u t) / gradSq (u t) ^ 3 * stretching (u t) ^ 2 := by
    unfold sv; have := g.ne'; have := e.ne'; field_simp
  have rhs : 5 / 8 * (yv (u t) + 1) * gradSq (pj (u t))
      = total (u t) / gradSq (u t) ^ 3 * (5 / 8 * gradSq (pj (u t)) * gradSq (u t) * lapSq (u t)) := by
    unfold yv; have := g.ne'; field_simp; ring
  rw [lhs, rhs]
  exact mul_le_mul_of_nonneg_left r (div_nonneg e.le (pow_nonneg g.le 3))

lemma ypos (D : Data a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (e : 0 < total (u t)) :
    0 < yv (u t) + 1 := by
  have g := G_pos D hu ht e
  have G := good_along D hu ht
  have h : 0 < lapSq (u t) := by
    have := grad_le_lap (i2 G)
    nlinarith [mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) (pow_pos Real.pi_pos 2)) g]
  have : yv (u t) + 1 = total (u t) * lapSq (u t) / gradSq (u t) ^ 2 := by unfold yv; ring
  rw [this]; exact div_pos (mul_pos e h) (pow_pos g 2)

theorem exhaustion_floor (D : Data a) (pl : Planar a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T)
    (e : 0 < total (u t)) (y6 : yv (u t) = 6) (s9 : sv (u t) = 9) :
    648 * (gradSq (u t) / total (u t)) ≤ 35 * gradSq (pj (u t)) := by
  have h := restriction_ys D pl hu ht e
  rw [y6, s9] at h
  linarith

theorem exhaustion_never (D : Data a) (pl : Planar a) (hu : MildSolution 2 1 T a u) {t0 t : ℝ} (h0 : 0 ≤ t0)
    (h01 : t0 ≤ t) (hT : t ≤ T) (e : 0 < total (u t))
    (low : gradSq (pj (u t0)) * Real.exp (-(8 * π ^ 2 * (t - t0))) < 648 * (4 * π ^ 2) / 35) :
    ¬ (yv (u t) = 6 ∧ sv (u t) = 9) := by
  rintro ⟨y6, s9⟩
  have ht : t ∈ Icc (0:ℝ) T := ⟨h0.trans h01, hT⟩
  have f := exhaustion_floor D pl hu ht e y6 s9
  have d := gh_decay D pl hu h0 h01 hT
  have mu : 4 * π ^ 2 ≤ gradSq (u t) / total (u t) := by
    rw [le_div_iff₀ e]; exact poinc (good_along D hu ht)
  linarith

theorem rho_law (D : Data a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (e : 0 < total (u t)) :
    HasDerivWithinAt (fun s => total (u s) / gradSq (u s)) (-(2 * (sv (u t) - yv (u t)))) (Icc 0 T) t := by
  have g := G_pos D hu ht e
  have h := (dE D hu ht).div (dG D hu ht) g.ne'
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun s => rfl) rfl).congr_deriv ?_
  unfold sv yv
  have := g.ne'
  field_simp
  ring

theorem duration (D : Data a) (pl : Planar a) (hu : MildSolution 2 1 T a u) {t0 t Y s1 d : ℝ} (h0 : 0 ≤ t0)
    (h01 : t0 ≤ t) (hT : t ≤ T) (s10 : 0 < s1) (d0 : 0 < d)
    (box : ∀ s ∈ Icc t0 t, 0 < total (u s) ∧ yv (u s) ≤ Y ∧ s1 ≤ sv (u s) ∧ d ≤ sv (u s) - yv (u s)) :
    t - t0 ≤ (total (u t0) / gradSq (u t0) - 8 * s1 ^ 2 / (5 * (Y + 1) * gradSq (pj (u t0)))) / (2 * d) := by
  have sub : Icc t0 t ⊆ Icc 0 T := Icc_subset_Icc h0 hT
  have m0 : t0 ∈ Icc t0 t := ⟨le_rfl, h01⟩
  have m1 : t ∈ Icc t0 t := ⟨h01, le_rfl⟩
  have floor : ∀ s ∈ Icc t0 t, 0 < Y + 1 ∧ s1 ^ 2 ≤ 5 / 8 * (Y + 1) * gradSq (pj (u s)) * (total (u s) / gradSq (u s)) := by
    intro s hs
    obtain ⟨e, yY, s1s, _⟩ := box s hs
    have g := G_pos D hu (sub hs) e
    have yp := ypos D hu (sub hs) e
    have Yp : 0 < Y + 1 := by linarith
    refine ⟨Yp, ?_⟩
    have r := restriction_ys D pl hu (sub hs) e
    have r2 : gradSq (u s) / total (u s) * s1 ^ 2 ≤ 5 / 8 * (Y + 1) * gradSq (pj (u s)) := by
      refine le_trans ?_ (r.trans ?_)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ s10.le s1s 2) (div_nonneg g.le e.le)
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (gradSq_nn _)
    have := mul_le_mul_of_nonneg_right r2 (div_nonneg e.le g.le)
    have id : gradSq (u s) / total (u s) * s1 ^ 2 * (total (u s) / gradSq (u s)) = s1 ^ 2 := by
      have := g.ne'; have := e.ne'; field_simp
    rwa [id] at this
  have D1 : ∀ s ∈ Icc t0 t, HasDerivWithinAt (fun r => total (u r) / gradSq (u r))
      (-(2 * (sv (u s) - yv (u s)))) (Icc t0 t) s := fun s hs => (rho_law D hu (sub hs) (box s hs).1).mono sub
  have cR : ContinuousOn (fun r => total (u r) / gradSq (u r)) (Icc t0 t) := fun s hs => (D1 s hs).continuousWithinAt
  have anti : AntitoneOn (fun s => total (u s) / gradSq (u s) + 2 * d * s) (Icc t0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t0 t)
      (f' := fun s => -(2 * (sv (u s) - yv (u s))) + 2 * d * 1)
      (cR.add (continuous_const.mul continuous_id).continuousOn) (fun s hs => ?_) (fun s hs => ?_)
    · exact ((D1 s (interior_subset hs)).mono interior_subset).add
        ((hasDerivAt_id s).const_mul (2 * d)).hasDerivWithinAt
    · have := (box s (interior_subset hs)).2.2.2
      linarith
  have a := anti m0 m1 h01
  simp only at a
  have f0 := (floor t0 m0).2
  have f1 := (floor t m1).2
  have Yp := (floor t0 m0).1
  have dec := gh_decay D pl hu h0 h01 hT
  have le1 : gradSq (pj (u t)) ≤ gradSq (pj (u t0)) := by
    refine dec.trans (mul_le_of_le_one_right (gradSq_nn _) (Real.exp_le_one_iff.2 ?_))
    have : 0 ≤ 8 * π ^ 2 * (t - t0) := mul_nonneg (by positivity) (sub_nonneg.2 h01)
    linarith
  have rho1 : 0 ≤ total (u t) / gradSq (u t) := div_nonneg (total_nn _) (gradSq_nn _)
  have G00 : 0 < gradSq (pj (u t0)) := by
    rcases (gradSq_nn (pj (u t0))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero, zero_mul] at f0
      exact absurd f0 (not_le.2 (pow_pos s10 2))
  have low : 8 * s1 ^ 2 / (5 * (Y + 1) * gradSq (pj (u t0))) ≤ total (u t) / gradSq (u t) := by
    rw [div_le_iff₀ (mul_pos (mul_pos (by norm_num) Yp) G00)]
    have : 5 / 8 * (Y + 1) * gradSq (pj (u t)) * (total (u t) / gradSq (u t))
        ≤ 5 / 8 * (Y + 1) * gradSq (pj (u t0)) * (total (u t) / gradSq (u t)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le1 (mul_nonneg (by norm_num) Yp.le)) rho1
    nlinarith
  rw [le_div_iff₀ (mul_pos two_pos d0)]
  nlinarith

def out (f : Field) : Field := fun k c => if modeSq k ≤ 125 then 0 else f k c

lemma out_le (f : Field) (k : Mode) (c : Fin 3) : ‖out f k c‖ ≤ ‖f k c‖ := by
  unfold out; split_ifs <;> simp

theorem outside_dissipation {f : Field} (G : Good f) : lapSq f - 500 * π ^ 2 * gradSq f ≤ lapSq (out f) := by
  have io : InHs 2 (out f) := (Jacobs.Geometry.Duration.hs_mono (out_le f) (i2 G)).1
  have s1 := Jacobs.Geometry.Near.summable_lap (i2 G)
  have s2 := (summable_grad (i2 G)).mul_left (500 * π ^ 2)
  have s3 := Jacobs.Geometry.Near.summable_lap io
  have h : lapSq f ≤ 500 * π ^ 2 * gradSq f + lapSq (out f) := by
    unfold lapSq gradSq
    rw [← tsum_mul_left, ← s2.tsum_add s3]
    refine Summable.tsum_le_tsum (fun k => ?_) s1 (s2.add s3)
    have w0 : 0 ≤ waveSq k := Jacobs.Geometry.Agmon.waveSq_nn k
    have e0 : 0 ≤ modeE f k := modeE_nn f k
    by_cases hk : modeSq k ≤ 125
    · have z : modeE (out f) k = 0 := by simp [modeE, out, hk]
      have wl : waveSq k ≤ 500 * π ^ 2 := by unfold waveSq; nlinarith [sq_nonneg π]
      rw [z, mul_zero, add_zero]
      have := mul_le_mul_of_nonneg_right wl (mul_nonneg w0 e0)
      nlinarith
    · have z : modeE (out f) k = modeE f k := by simp [modeE, out, hk]
      rw [z]
      have : 0 ≤ 500 * π ^ 2 * (waveSq k * modeE f k) := mul_nonneg (by positivity) (mul_nonneg w0 e0)
      linarith
  linarith

theorem escape (D : Data a) (hu : MildSolution 2 1 T a u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (e : 0 < total (u t)) :
    ((yv (u t) + 1) * (gradSq (u t) / total (u t)) - 500 * π ^ 2) * gradSq (u t) ≤ lapSq (out (u t)) := by
  have g := G_pos D hu ht e
  have h := outside_dissipation (good_along D hu ht)
  have id : ((yv (u t) + 1) * (gradSq (u t) / total (u t)) - 500 * π ^ 2) * gradSq (u t)
      = lapSq (u t) - 500 * π ^ 2 * gradSq (u t) := by
    unfold yv; have := g.ne'; have := e.ne'; field_simp; ring
  rw [id]; exact h

end Jacobs.Geometry.Supply
