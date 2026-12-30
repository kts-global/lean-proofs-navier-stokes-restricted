import Mathlib

set_option autoImplicit false

open MeasureTheory Set Matrix
open scoped BigOperators Real ENNReal

namespace Jacobs.Geometry.Strain

lemma cubic_real (x y z : ℝ) (h : x + y + z = 0) : 54 * (x * y * z) ^ 2 ≤ (x ^ 2 + y ^ 2 + z ^ 2) ^ 3 := by
  have hz : z = -x - y := by linarith
  subst hz
  nlinarith [sq_nonneg ((x - y) * (2 * x + y) * (x + 2 * y))]

theorem det_bound (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : S.IsHermitian) (htr : S.trace = 0) :
    54 * S.det ^ 2 ≤ (∑ i, ∑ j, S i j ^ 2) ^ 3 := by
  have hsq : ∑ i, ∑ j, S i j ^ 2 = ∑ i, hS.eigenvalues i ^ 2 := by
    have h1 : ∑ i, ∑ j, S i j ^ 2 = (S * S).trace := by
      unfold Matrix.trace
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : S j i = S i j := by
        have := hS.apply i j
        simpa using this
      rw [e, pow_two]
    have h2 : (S * S).trace = ∑ i, hS.eigenvalues i ^ 2 := by
      set U := hS.eigenvectorUnitary with hU
      set d : Matrix (Fin 3) (Fin 3) ℝ := diagonal (RCLike.ofReal ∘ hS.eigenvalues) with hd
      have hs : S = (U : Matrix (Fin 3) (Fin 3) ℝ) * d * star (U : Matrix (Fin 3) (Fin 3) ℝ) := by
        have := hS.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply] at this
        exact this
      have hu : star (U : Matrix (Fin 3) (Fin 3) ℝ) * (U : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
        Unitary.coe_star_mul_self U
      have hSS : S * S = (U : Matrix (Fin 3) (Fin 3) ℝ) * (d * d) * star (U : Matrix (Fin 3) (Fin 3) ℝ) := by
        calc S * S = ((U : Matrix (Fin 3) (Fin 3) ℝ) * d * star (U : Matrix (Fin 3) (Fin 3) ℝ)) *
              ((U : Matrix (Fin 3) (Fin 3) ℝ) * d * star (U : Matrix (Fin 3) (Fin 3) ℝ)) := by rw [← hs]
          _ = (U : Matrix (Fin 3) (Fin 3) ℝ) * d * (star (U : Matrix (Fin 3) (Fin 3) ℝ) *
              (U : Matrix (Fin 3) (Fin 3) ℝ)) * d * star (U : Matrix (Fin 3) (Fin 3) ℝ) := by
                simp only [Matrix.mul_assoc]
          _ = _ := by rw [hu, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hSS, Matrix.trace_mul_cycle, hu, Matrix.one_mul, hd, diagonal_mul_diagonal, trace_diagonal]
      exact Finset.sum_congr rfl fun i _ => by simp [pow_two]
    exact h1.trans h2
  have hdet : S.det = ∏ i, hS.eigenvalues i := by
    have := hS.det_eq_prod_eigenvalues
    simpa using this
  have h0 : ∑ i, hS.eigenvalues i = 0 := by
    have := hS.trace_eq_sum_eigenvalues
    rw [htr] at this
    simpa using this.symm
  rw [hsq, hdet, Fin.prod_univ_three, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at h0
  exact cubic_real _ _ _ h0

lemma line_bound (h : ℝ → ℝ) (hc : ContDiff ℝ 1 h) (hs : HasCompactSupport h) (b : ℝ) :
    ‖h b‖ₑ ≤ 2⁻¹ * ∫⁻ t, ‖deriv h t‖ₑ := by
  have hi : Integrable (deriv h) := (hc.continuous_deriv le_rfl).integrable_of_hasCompactSupport hs.deriv
  have a : ‖h b‖ ≤ ∫ t in Iic b, ‖deriv h t‖ := by
    rw [← hs.integral_Iic_deriv_eq hc b]
    exact norm_integral_le_integral_norm _
  have c : ‖h b‖ ≤ ∫ t in Ioi b, ‖deriv h t‖ := by
    have e := hs.integral_Ioi_deriv_eq hc b
    have : ‖h b‖ = ‖∫ t in Ioi b, deriv h t‖ := by rw [e, norm_neg]
    rw [this]
    exact norm_integral_le_integral_norm _
  have s := intervalIntegral.integral_Iic_add_Ioi (b := b) (μ := volume) hi.norm.integrableOn hi.norm.integrableOn
  have key : ‖h b‖ ≤ 2⁻¹ * ∫ t, ‖deriv h t‖ := by linarith
  have e1 : ∫⁻ t, ‖deriv h t‖ₑ = ENNReal.ofReal (∫ t, ‖deriv h t‖) :=
    (ofReal_integral_norm_eq_lintegral_enorm hi).symm
  rw [e1, ← ofReal_norm_eq_enorm]
  refine (ENNReal.ofReal_le_ofReal key).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos two_pos]
  norm_num

lemma cs_half {α : Type*} [MeasurableSpace α] (μ : Measure α) (a b : α → ℝ≥0∞) (ha : Measurable a)
    (hb : Measurable b) :
    ∫⁻ x, a x ^ (1/2:ℝ) * b x ^ (1/2:ℝ) ∂μ ≤ (∫⁻ x, a x ∂μ) ^ (1/2:ℝ) * (∫⁻ x, b x ∂μ) ^ (1/2:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := fun x => a x ^ (1/2:ℝ)) (g := fun x => b x ^ (1/2:ℝ))
    (ha.pow_const _).aemeasurable (hb.pow_const _).aemeasurable
  have e : ∀ y : ℝ≥0∞, (y ^ (1/2:ℝ)) ^ (2:ℝ) = y := fun y => by
    rw [← ENNReal.rpow_mul]; norm_num
  simpa only [Pi.mul_apply, e] using h

abbrev R3 := ℝ × ℝ × ℝ

noncomputable def D1 (g : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ g p (1, 0, 0)
noncomputable def D2 (g : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ g p (0, 1, 0)
noncomputable def D3 (g : R3 → ℝ) (p : R3) : ℝ := fderiv ℝ g p (0, 0, 1)

lemma cont_D (g : R3 → ℝ) (hg : ContDiff ℝ 1 g) (v : R3) : Continuous fun p => fderiv ℝ g p v :=
  (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const

lemma axis_bound (g : R3 → ℝ) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) (ι : ℝ → R3) (v : R3)
    (hι : Isometry ι) (hιs : ContDiff ℝ 1 ι) (hd : ∀ t, HasDerivAt ι v t) (b : ℝ) :
    ‖g (ι b)‖ₑ ≤ 2⁻¹ * ∫⁻ t, ‖fderiv ℝ g (ι t) v‖ₑ := by
  have h := line_bound (g ∘ ι) (hg.comp hιs) (hs.comp_isClosedEmbedding hι.isClosedEmbedding) b
  have e : ∀ t, deriv (g ∘ ι) t = fderiv ℝ g (ι t) v := fun t =>
    (((hg.differentiable one_ne_zero) (ι t)).hasFDerivAt.comp_hasDerivAt t (hd t)).deriv
  simpa only [Function.comp, e] using h

theorem gagliardo_one (g : R3 → ℝ) (hg : ContDiff ℝ 1 g) (hs : HasCompactSupport g) :
    ∫⁻ p, ‖g p‖ₑ ^ (3/2:ℝ) ≤ (2⁻¹ * ∫⁻ p, ‖D1 g p‖ₑ) ^ (1/2:ℝ) * (2⁻¹ * ∫⁻ p, ‖D2 g p‖ₑ) ^ (1/2:ℝ)
      * (2⁻¹ * ∫⁻ p, ‖D3 g p‖ₑ) ^ (1/2:ℝ) := by
  set a : ℝ → ℝ → ℝ≥0∞ := fun y z => 2⁻¹ * ∫⁻ x, ‖D1 g (x, y, z)‖ₑ with ha
  set b : ℝ → ℝ → ℝ≥0∞ := fun x z => 2⁻¹ * ∫⁻ y, ‖D2 g (x, y, z)‖ₑ with hb
  set c : ℝ → ℝ → ℝ≥0∞ := fun x y => 2⁻¹ * ∫⁻ z, ‖D3 g (x, y, z)‖ₑ with hc
  have m1 : Measurable fun p : R3 => ‖D1 g p‖ₑ := (cont_D g hg _).measurable.enorm
  have m2 : Measurable fun p : R3 => ‖D2 g p‖ₑ := (cont_D g hg _).measurable.enorm
  have m3 : Measurable fun p : R3 => ‖D3 g p‖ₑ := (cont_D g hg _).measurable.enorm
  have ma : Measurable fun q : ℝ × ℝ => a q.1 q.2 := by
    refine Measurable.const_mul ?_ _
    exact Measurable.lintegral_prod_left' (f := fun w : ℝ × (ℝ × ℝ) => ‖D1 g w‖ₑ) m1
  have mb : Measurable fun q : ℝ × ℝ => b q.1 q.2 := by
    refine Measurable.const_mul ?_ _
    refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × ℝ) × ℝ => ‖D2 g (w.1.1, w.2, w.1.2)‖ₑ) ?_
    exact m2.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd))
  have mc : Measurable fun q : ℝ × ℝ => c q.1 q.2 := by
    refine Measurable.const_mul ?_ _
    refine Measurable.lintegral_prod_right' (f := fun w : (ℝ × ℝ) × ℝ => ‖D3 g (w.1.1, w.1.2, w.2)‖ₑ) ?_
    exact m3.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have ma_z : ∀ y, Measurable fun z => a y z := fun y => ma.comp measurable_prodMk_left
  have mb_z : ∀ x, Measurable fun z => b x z := fun x => mb.comp measurable_prodMk_left
  have mc_y : ∀ x, Measurable fun y => c x y := fun x => mc.comp measurable_prodMk_left
  have pt : ∀ x y z, ‖g (x, y, z)‖ₑ ^ (3/2:ℝ) ≤ c x y ^ (1/2:ℝ) * (a y z ^ (1/2:ℝ) * b x z ^ (1/2:ℝ)) := by
    intro x y z
    have h1 : ‖g (x, y, z)‖ₑ ≤ a y z := by
      have := axis_bound g hg hs (fun t => (t, y, z)) (1, 0, 0)
        (Isometry.of_dist_eq fun s t => by simp [Prod.dist_eq]) (contDiff_id.prodMk contDiff_const)
        (fun t => (hasDerivAt_id t).prodMk (hasDerivAt_const t (y, z))) x
      exact this
    have h2 : ‖g (x, y, z)‖ₑ ≤ b x z := by
      have := axis_bound g hg hs (fun t => (x, t, z)) (0, 1, 0)
        (Isometry.of_dist_eq fun s t => by simp [Prod.dist_eq])
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
        (fun t => (hasDerivAt_const t x).prodMk ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))) y
      exact this
    have h3 : ‖g (x, y, z)‖ₑ ≤ c x y := by
      have := axis_bound g hg hs (fun t => (x, y, t)) (0, 0, 1)
        (Isometry.of_dist_eq fun s t => by simp [Prod.dist_eq])
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
        (fun t => (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))) z
      exact this
    have e : ‖g (x, y, z)‖ₑ ^ (3/2:ℝ) = ‖g (x, y, z)‖ₑ ^ (1/2:ℝ) * (‖g (x, y, z)‖ₑ ^ (1/2:ℝ)
        * ‖g (x, y, z)‖ₑ ^ (1/2:ℝ)) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
        ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    rw [e]
    exact mul_le_mul' (ENNReal.rpow_le_rpow h3 (by norm_num))
      (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num)) (ENNReal.rpow_le_rpow h2 (by norm_num)))

  have mg : Measurable fun p : R3 => ‖g p‖ₑ ^ (3/2:ℝ) := hg.continuous.measurable.enorm.pow_const _
  have split : ∫⁻ p, ‖g p‖ₑ ^ (3/2:ℝ) = ∫⁻ x, ∫⁻ y, ∫⁻ z, ‖g (x, y, z)‖ₑ ^ (3/2:ℝ) := by
    rw [Measure.volume_eq_prod, lintegral_prod _ mg.aemeasurable]
    refine lintegral_congr fun x => ?_
    exact lintegral_prod (fun w : ℝ × ℝ => ‖g (x, w)‖ₑ ^ (3/2:ℝ)) (mg.comp measurable_prodMk_left).aemeasurable
  set az : ℝ → ℝ≥0∞ := fun y => ∫⁻ z, a y z with haz
  set bz : ℝ → ℝ≥0∞ := fun x => ∫⁻ z, b x z with hbz
  set cy : ℝ → ℝ≥0∞ := fun x => ∫⁻ y, c x y with hcy
  have maz : Measurable az := ma.lintegral_prod_right'
  have mbz : Measurable bz := mb.lintegral_prod_right'
  have mcy : Measurable cy := mc.lintegral_prod_right'
  have s1 : ∀ x y, ∫⁻ z, ‖g (x, y, z)‖ₑ ^ (3/2:ℝ) ≤ c x y ^ (1/2:ℝ) * (az y ^ (1/2:ℝ) * bz x ^ (1/2:ℝ)) := by
    intro x y
    refine (lintegral_mono (pt x y)).trans ?_
    have hm : Measurable fun z => a y z ^ (1/2:ℝ) * b x z ^ (1/2:ℝ) := ((ma_z y).pow_const _).mul ((mb_z x).pow_const _)
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (cs_half _ _ _ (ma_z y) (mb_z x))
  have s2 : ∀ x, ∫⁻ y, ∫⁻ z, ‖g (x, y, z)‖ₑ ^ (3/2:ℝ)
      ≤ bz x ^ (1/2:ℝ) * (cy x ^ (1/2:ℝ) * (∫⁻ y, az y) ^ (1/2:ℝ)) := by
    intro x
    have e : ∀ y, c x y ^ (1/2:ℝ) * (az y ^ (1/2:ℝ) * bz x ^ (1/2:ℝ))
        = bz x ^ (1/2:ℝ) * (c x y ^ (1/2:ℝ) * az y ^ (1/2:ℝ)) := fun y => by ring
    refine (lintegral_mono (s1 x)).trans ?_
    simp_rw [e]
    have hm : Measurable fun y => c x y ^ (1/2:ℝ) * az y ^ (1/2:ℝ) := ((mc_y x).pow_const _).mul (maz.pow_const _)
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (cs_half _ _ _ (mc_y x) maz)
  have s3 : ∫⁻ x, ∫⁻ y, ∫⁻ z, ‖g (x, y, z)‖ₑ ^ (3/2:ℝ)
      ≤ (∫⁻ y, az y) ^ (1/2:ℝ) * ((∫⁻ x, bz x) ^ (1/2:ℝ) * (∫⁻ x, cy x) ^ (1/2:ℝ)) := by
    have e : ∀ x, bz x ^ (1/2:ℝ) * (cy x ^ (1/2:ℝ) * (∫⁻ y, az y) ^ (1/2:ℝ))
        = (∫⁻ y, az y) ^ (1/2:ℝ) * (bz x ^ (1/2:ℝ) * cy x ^ (1/2:ℝ)) := fun x => by ring
    refine (lintegral_mono s2).trans ?_
    simp_rw [e]
    have hm : Measurable fun x => bz x ^ (1/2:ℝ) * cy x ^ (1/2:ℝ) := (mbz.pow_const _).mul (mcy.pow_const _)
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (cs_half _ _ _ mbz mcy)

  have half : (2:ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
  have t1 : ∫⁻ y, az y = 2⁻¹ * ∫⁻ p, ‖D1 g p‖ₑ := by
    have e : ∫⁻ y, az y = ∫⁻ q : ℝ × ℝ, a q.1 q.2 := by
      rw [Measure.volume_eq_prod, lintegral_prod _ ma.aemeasurable]
    have f : ∫⁻ p, ‖D1 g p‖ₑ = ∫⁻ q : ℝ × ℝ, ∫⁻ x, ‖D1 g (x, q.1, q.2)‖ₑ := by
      rw [Measure.volume_eq_prod, lintegral_prod_symm' _ m1]
    rw [e, f]
    exact lintegral_const_mul' _ _ half
  have t2 : ∫⁻ x, bz x = 2⁻¹ * ∫⁻ p, ‖D2 g p‖ₑ := by
    have f : ∫⁻ p, ‖D2 g p‖ₑ = ∫⁻ x, ∫⁻ z, ∫⁻ y, ‖D2 g (x, y, z)‖ₑ := by
      rw [Measure.volume_eq_prod, lintegral_prod _ m2.aemeasurable]
      refine lintegral_congr fun x => ?_
      exact lintegral_prod_symm' (fun w : ℝ × ℝ => ‖D2 g (x, w)‖ₑ) (m2.comp measurable_prodMk_left)
    have e : ∀ x, bz x = 2⁻¹ * ∫⁻ z, ∫⁻ y, ‖D2 g (x, y, z)‖ₑ := fun x => lintegral_const_mul' _ _ half
    simp_rw [e]
    rw [f, lintegral_const_mul' _ _ half]
  have t3 : ∫⁻ x, cy x = 2⁻¹ * ∫⁻ p, ‖D3 g p‖ₑ := by
    have f : ∫⁻ p, ‖D3 g p‖ₑ = ∫⁻ x, ∫⁻ y, ∫⁻ z, ‖D3 g (x, y, z)‖ₑ := by
      rw [Measure.volume_eq_prod, lintegral_prod _ m3.aemeasurable]
      refine lintegral_congr fun x => ?_
      exact lintegral_prod (fun w : ℝ × ℝ => ‖D3 g (x, w)‖ₑ) (m3.comp measurable_prodMk_left).aemeasurable
    have e : ∀ x, cy x = 2⁻¹ * ∫⁻ y, ∫⁻ z, ‖D3 g (x, y, z)‖ₑ := fun x => lintegral_const_mul' _ _ half
    simp_rw [e]
    rw [f, lintegral_const_mul' _ _ half]
  rw [split]
  refine s3.trans (le_of_eq ?_)
  rw [t1, t2, t3, mul_assoc]

lemma int_cs (f g : R3 → ℝ) (hf : Continuous f) (hg : Continuous g) (cf : HasCompactSupport f)
    (cg : HasCompactSupport g) (f0 : ∀ p, 0 ≤ f p) (g0 : ∀ p, 0 ≤ g p) :
    (∫ p, f p * g p) ^ 2 ≤ (∫ p, f p ^ 2) * (∫ p, g p ^ 2) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := (volume : Measure R3)) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall f0) (Filter.Eventually.of_forall g0)
    (hf.memLp_of_hasCompactSupport cf) (hg.memLp_of_hasCompactSupport cg)
  simp only [Real.rpow_two] at h
  have A : 0 ≤ ∫ p, f p ^ 2 := integral_nonneg fun p => sq_nonneg _
  have B : 0 ≤ ∫ p, g p ^ 2 := integral_nonneg fun p => sq_nonneg _
  have P : 0 ≤ ∫ p, f p * g p := integral_nonneg fun p => mul_nonneg (f0 p) (g0 p)
  have e : ∀ y : ℝ, 0 ≤ y → (y ^ (1/2:ℝ)) ^ 2 = y := fun y hy => by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hy]
  have := pow_le_pow_left₀ P h 2
  rwa [mul_pow, e _ A, e _ B] at this

structure Field3 where
  S : Fin 3 → Fin 3 → R3 → ℝ
  smooth : ∀ i j, ContDiff ℝ 1 (S i j)
  supp : ∀ i j, HasCompactSupport (S i j)
  symm : ∀ p i j, S j i p = S i j p
  trace : ∀ p, ∑ i, S i i p = 0

namespace Field3

variable (F : Field3)

noncomputable def n2 (p : R3) : ℝ := ∑ i, ∑ j, F.S i j p ^ 2
noncomputable def m (v : R3) (p : R3) : ℝ := ∑ i, ∑ j, (fderiv ℝ (F.S i j) p v) ^ 2
noncomputable def det (p : R3) : ℝ := (Matrix.of fun i j => F.S i j p).det
noncomputable def E : ℝ := ∫ p, F.n2 p
noncomputable def D : ℝ := (∫ p, F.m (1,0,0) p) + (∫ p, F.m (0,1,0) p) + ∫ p, F.m (0,0,1) p

lemma n2_nn (p : R3) : 0 ≤ F.n2 p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma m_nn (v p : R3) : 0 ≤ F.m v p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma n2_smooth : ContDiff ℝ 1 F.n2 :=
  ContDiff.sum fun i _ => ContDiff.sum fun j _ => (F.smooth i j).pow 2

lemma n2_supp : HasCompactSupport F.n2 := by
  have h : ∀ i j, HasCompactSupport fun p => F.S i j p ^ 2 := fun i j => by
    have := (F.supp i j).comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact this
  have e : F.n2 = fun p => ∑ q : Fin 3 × Fin 3, F.S q.1 q.2 p ^ 2 := by
    funext p; rw [Fintype.sum_prod_type]; rfl
  rw [e]
  have : ∀ s : Finset (Fin 3 × Fin 3), HasCompactSupport fun p => ∑ q ∈ s, F.S q.1 q.2 p ^ 2 := by
    intro s
    induction s using Finset.induction with
    | empty => simp [HasCompactSupport.zero]; exact HasCompactSupport.zero
    | insert q s hq ih =>
      simp_rw [Finset.sum_insert hq]
      exact (h q.1 q.2).add ih
  exact this _

lemma m_cont (v : R3) : Continuous (F.m v) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (cont_D _ (F.smooth i j) v).pow 2

lemma m_supp (v : R3) : HasCompactSupport (F.m v) := by
  refine HasCompactSupport.of_support_subset_isCompact F.n2_supp fun p hp => ?_
  by_contra hn
  apply hp
  have h0 : ∀ i j, fderiv ℝ (F.S i j) p v = 0 := by
    intro i j
    have z : F.S i j =ᶠ[nhds p] 0 := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hn)] with q hq
      have : ∑ i, ∑ j, F.S i j q ^ 2 = 0 := hq
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 this i
        (Finset.mem_univ i)
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
      exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
    rw [z.fderiv_eq]
    simp
  unfold m
  simp [h0]

lemma partial_le (v : R3) (p : R3) :
    |fderiv ℝ (fun q => F.n2 q ^ 2) p v| ≤ 4 * (F.n2 p * Real.sqrt (F.n2 p)) * Real.sqrt (F.m v p) := by
  have hd : ∀ i j, HasFDerivAt (F.S i j) (fderiv ℝ (F.S i j) p) p := fun i j =>
    ((F.smooth i j).differentiable one_ne_zero p).hasFDerivAt
  have h2 : HasFDerivAt F.n2 (∑ i, ∑ j, (2 * F.S i j p) • fderiv ℝ (F.S i j) p) p := by
    have h := HasFDerivAt.sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      HasFDerivAt.sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) => (hd i j).pow 2
    have e : F.n2 = ∑ i, ∑ j, fun q => F.S i j q ^ 2 := by
      funext q; simp [n2, Finset.sum_apply]
    rw [e]
    refine h.congr_fderiv ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    norm_num
  have h4 := h2.pow 2
  rw [h4.fderiv]
  have val : ((2 • F.n2 p ^ (2 - 1)) • ∑ i, ∑ j, (2 * F.S i j p) • fderiv ℝ (F.S i j) p) v
      = 4 * F.n2 p * ∑ q : Fin 3 × Fin 3, F.S q.1 q.2 p * fderiv ℝ (F.S q.1 q.2) p v := by
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
      nsmul_eq_mul]
    rw [Fintype.sum_prod_type]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [val, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (F.n2_nn p))]
  have cs : |∑ q : Fin 3 × Fin 3, F.S q.1 q.2 p * fderiv ℝ (F.S q.1 q.2) p v|
      ≤ Real.sqrt (F.n2 p) * Real.sqrt (F.m v p) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun q : Fin 3 × Fin 3 => F.S q.1 q.2 p)
      (fun q => fderiv ℝ (F.S q.1 q.2) p v)
    have e1 : ∑ q : Fin 3 × Fin 3, F.S q.1 q.2 p ^ 2 = F.n2 p := by rw [Fintype.sum_prod_type]; rfl
    have e2 : ∑ q : Fin 3 × Fin 3, (fderiv ℝ (F.S q.1 q.2) p v) ^ 2 = F.m v p := by
      rw [Fintype.sum_prod_type]; rfl
    rw [e1, e2] at h
    rw [← Real.sqrt_mul (F.n2_nn p)]
    exact Real.abs_le_sqrt h
  refine (mul_le_mul_of_nonneg_left cs (mul_nonneg (by norm_num) (F.n2_nn p))).trans (le_of_eq ?_)
  ring

lemma int_n2_pow_nn (k : ℕ) : 0 ≤ ∫ p, F.n2 p ^ k := integral_nonneg fun p => pow_nonneg (F.n2_nn p) k

lemma sq_rpow_three_halves (y : ℝ) (hy : 0 ≤ y) : (y ^ 2) ^ (3/2:ℝ) = y ^ 3 := by
  rw [← Real.rpow_two y, ← Real.rpow_mul hy, show (2:ℝ) * (3/2) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]

set_option maxHeartbeats 2000000 in

theorem sobolev : ∫ p, F.n2 p ^ 3 ≤ 64 / 27 * F.D ^ 3 := by
  obtain ⟨g, hg⟩ : ∃ g : R3 → ℝ, g = fun q => F.n2 q ^ 2 := ⟨_, rfl⟩
  have gs : ContDiff ℝ 1 g := by rw [hg]; exact F.n2_smooth.pow 2
  have gc : HasCompactSupport g := by
    rw [hg]; exact F.n2_supp.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  set X : ℝ := ∫ p, F.n2 p ^ 3 with hX
  have X0 : 0 ≤ X := F.int_n2_pow_nn 3
  set r : R3 → ℝ := fun p => F.n2 p * Real.sqrt (F.n2 p) with hr
  have rc : Continuous r := F.n2_smooth.continuous.mul F.n2_smooth.continuous.sqrt
  have rs : HasCompactSupport r := F.n2_supp.mul_right
  have r0 : ∀ p, 0 ≤ r p := fun p => mul_nonneg (F.n2_nn p) (Real.sqrt_nonneg _)
  have r2 : ∀ p, r p ^ 2 = F.n2 p ^ 3 := fun p => by
    simp only [hr]; rw [mul_pow, Real.sq_sqrt (F.n2_nn p)]; ring
  have axis : ∀ v : R3, ∫ p, |fderiv ℝ g p v| ≤ 4 * (Real.sqrt X * Real.sqrt (∫ p, F.m v p)) := by
    intro v
    have sc : Continuous fun p => Real.sqrt (F.m v p) := (F.m_cont v).sqrt
    have ss : HasCompactSupport fun p => Real.sqrt (F.m v p) := (F.m_supp v).comp_left Real.sqrt_zero
    have i1 : Integrable fun p => |fderiv ℝ g p v| :=
      ((cont_D g gs v).abs).integrable_of_hasCompactSupport
        ((gc.fderiv_apply (𝕜 := ℝ) v).comp_left (g := fun t : ℝ => |t|) abs_zero)
    have i2 : Integrable fun p => 4 * (r p * Real.sqrt (F.m v p)) :=
      ((rc.mul sc).integrable_of_hasCompactSupport rs.mul_right).const_mul 4
    have h1 : ∫ p, |fderiv ℝ g p v| ≤ ∫ p, 4 * (r p * Real.sqrt (F.m v p)) :=
      integral_mono i1 i2 fun p => by
        have := F.partial_le v p
        rw [← hg] at this
        show |fderiv ℝ g p v| ≤ 4 * (r p * Real.sqrt (F.m v p))
        refine this.trans (le_of_eq ?_)
        simp only [hr]
        ring
    rw [integral_const_mul] at h1
    have h2 := int_cs r (fun p => Real.sqrt (F.m v p)) rc sc rs ss r0 fun p => Real.sqrt_nonneg _
    have e2 : (fun p => r p ^ 2) = fun p => F.n2 p ^ 3 := funext r2
    have e3 : (fun p => Real.sqrt (F.m v p) ^ 2) = fun p => F.m v p := funext fun p => Real.sq_sqrt (F.m_nn v p)
    rw [e2, e3] at h2
    have M0 : 0 ≤ ∫ p, F.m v p := integral_nonneg fun p => F.m_nn v p
    have h3 : ∫ p, r p * Real.sqrt (F.m v p) ≤ Real.sqrt X * Real.sqrt (∫ p, F.m v p) := by
      rw [← Real.sqrt_mul X0]
      exact Real.le_sqrt_of_sq_le h2
    exact h1.trans (mul_le_mul_of_nonneg_left h3 (by norm_num))
  have gn := gagliardo_one g gs gc
  have lhs : ∫⁻ p, ‖g p‖ₑ ^ (3/2:ℝ) = ENNReal.ofReal X := by
    have e : ∀ p, ‖g p‖ₑ ^ (3/2:ℝ) = ENNReal.ofReal (F.n2 p ^ 3) := fun p => by
      have hp : g p = F.n2 p ^ 2 := by rw [hg]
      have h0 : 0 ≤ F.n2 p ^ 2 := sq_nonneg _
      rw [hp, Real.enorm_of_nonneg h0, ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num),
        sq_rpow_three_halves _ (F.n2_nn p)]
    simp_rw [e]
    have cs3 : HasCompactSupport (fun p => F.n2 p ^ 3) :=
      F.n2_supp.comp_left (g := fun t : ℝ => t ^ 3) (by norm_num)
    have cc3 : Continuous (fun p => F.n2 p ^ 3) := F.n2_smooth.continuous.pow 3
    have ic : Integrable fun p => F.n2 p ^ 3 := cc3.integrable_of_hasCompactSupport cs3
    exact (ofReal_integral_eq_lintegral_ofReal ic (Filter.Eventually.of_forall fun p =>
      pow_nonneg (F.n2_nn p) 3)).symm
  have rhs : ∀ v : R3, (2⁻¹ * ∫⁻ p, ‖fderiv ℝ g p v‖ₑ) ^ (1/2:ℝ)
      = ENNReal.ofReal (Real.sqrt (2⁻¹ * ∫ p, |fderiv ℝ g p v|)) := by
    intro v
    have i1 : Integrable fun p => fderiv ℝ g p v :=
      (cont_D g gs v).integrable_of_hasCompactSupport (gc.fderiv_apply (𝕜 := ℝ) v)
    have e : ∫⁻ p, ‖fderiv ℝ g p v‖ₑ = ENNReal.ofReal (∫ p, |fderiv ℝ g p v|) := by
      have := (ofReal_integral_norm_eq_lintegral_enorm i1).symm
      simpa only [Real.norm_eq_abs] using this
    have I0 : 0 ≤ ∫ p, |fderiv ℝ g p v| := integral_nonneg fun p => abs_nonneg _
    have two : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num
    rw [e, two, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by norm_num) I0)
      (by norm_num), ← Real.sqrt_eq_rpow]
  unfold D1 D2 D3 at gn
  rw [lhs, rhs, rhs, rhs, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))] at gn

  set M1 := ∫ p, F.m (1,0,0) p with hM1
  set M2 := ∫ p, F.m (0,1,0) p with hM2
  set M3 := ∫ p, F.m (0,0,1) p with hM3
  have M10 : 0 ≤ M1 := integral_nonneg fun p => F.m_nn _ p
  have M20 : 0 ≤ M2 := integral_nonneg fun p => F.m_nn _ p
  have M30 : 0 ≤ M3 := integral_nonneg fun p => F.m_nn _ p
  have bnd : ∀ v : R3, 2⁻¹ * ∫ p, |fderiv ℝ g p v| ≤ 2 * (Real.sqrt X * Real.sqrt (∫ p, F.m v p)) := by
    intro v
    have := axis v
    linarith
  have I0 : ∀ v : R3, 0 ≤ 2⁻¹ * ∫ p, |fderiv ℝ g p v| := fun v =>
    mul_nonneg (by norm_num) (integral_nonneg fun p => abs_nonneg _)
  have sq : X ^ 2 ≤ (2⁻¹ * ∫ p, |fderiv ℝ g p (1,0,0)|) * (2⁻¹ * ∫ p, |fderiv ℝ g p (0,1,0)|)
      * (2⁻¹ * ∫ p, |fderiv ℝ g p (0,0,1)|) := by
    have := pow_le_pow_left₀ X0 gn 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (I0 _), Real.sq_sqrt (I0 _), Real.sq_sqrt (I0 _)] at this
  have prod : X ^ 2 ≤ 8 * (Real.sqrt X) ^ 3 * (Real.sqrt M1 * Real.sqrt M2 * Real.sqrt M3) := by
    refine sq.trans ((mul_le_mul (mul_le_mul (bnd (1,0,0)) (bnd (0,1,0)) (I0 _)
      (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))) (bnd (0,0,1)) (I0 _)
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
        (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))).trans (le_of_eq ?_))
    rw [← hM1, ← hM2, ← hM3]
    ring
  have four : X ^ 4 ≤ 64 * X ^ 3 * (M1 * M2 * M3) := by
    have := pow_le_pow_left₀ (sq_nonneg X) prod 2
    have e : (8 * (Real.sqrt X) ^ 3 * (Real.sqrt M1 * Real.sqrt M2 * Real.sqrt M3)) ^ 2
        = 64 * ((Real.sqrt X) ^ 2) ^ 3 * ((Real.sqrt M1) ^ 2 * (Real.sqrt M2) ^ 2 * (Real.sqrt M3) ^ 2) := by
      ring
    rw [e, Real.sq_sqrt X0, Real.sq_sqrt M10, Real.sq_sqrt M20, Real.sq_sqrt M30, ← pow_mul] at this
    exact this
  have D0 : F.D = M1 + M2 + M3 := rfl
  have amgm : M1 * M2 * M3 ≤ (F.D / 3) ^ 3 := by
    rw [D0]
    nlinarith [mul_nonneg M10 (sq_nonneg (M2 - M3)), mul_nonneg M20 (sq_nonneg (M1 - M3)),
      mul_nonneg M30 (sq_nonneg (M1 - M2)), mul_nonneg (add_nonneg (add_nonneg M10 M20) M30)
        (add_nonneg (add_nonneg (sq_nonneg (M1 - M2)) (sq_nonneg (M2 - M3))) (sq_nonneg (M1 - M3)))]
  have DD : 0 ≤ F.D := by rw [D0]; exact add_nonneg (add_nonneg M10 M20) M30
  rcases eq_or_lt_of_le X0 with hz | hp
  · rw [← hz]; positivity
  have h5 : X ≤ 64 * (M1 * M2 * M3) := by
    have h6 : X ^ 3 * X ≤ X ^ 3 * (64 * (M1 * M2 * M3)) := by
      calc X ^ 3 * X = X ^ 4 := by ring
        _ ≤ 64 * X ^ 3 * (M1 * M2 * M3) := four
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 (pow_pos hp 3)
  calc X ≤ 64 * (M1 * M2 * M3) := h5
    _ ≤ 64 * (F.D / 3) ^ 3 := mul_le_mul_of_nonneg_left amgm (by norm_num)
    _ = 64 / 27 * F.D ^ 3 := by ring

theorem det_fourth : (4 * |∫ p, F.det p|) ^ 4 ≤ 4096 / 19683 * F.E ^ 3 * F.D ^ 3 := by
  set r : R3 → ℝ := fun p => F.n2 p * Real.sqrt (F.n2 p) with hr
  set s : R3 → ℝ := fun p => Real.sqrt (F.n2 p) with hs
  have rc : Continuous r := F.n2_smooth.continuous.mul F.n2_smooth.continuous.sqrt
  have rs : HasCompactSupport r := F.n2_supp.mul_right
  have sc : Continuous s := F.n2_smooth.continuous.sqrt
  have ss : HasCompactSupport s := F.n2_supp.comp_left Real.sqrt_zero
  set J := ∫ p, r p with hJ
  have J0 : 0 ≤ J := integral_nonneg fun p => mul_nonneg (F.n2_nn p) (Real.sqrt_nonneg _)
  set c : ℝ := 3 * Real.sqrt 6 with hc
  have c0 : 0 < c := by positivity
  have pt : ∀ p, |F.det p| ≤ r p / c := by
    intro p
    have hH : (Matrix.of fun i j => F.S i j p).IsHermitian := by
      refine Matrix.IsHermitian.ext fun i j => ?_
      simpa using F.symm p i j
    have ht : (Matrix.of fun i j => F.S i j p).trace = 0 := by
      simpa [Matrix.trace] using F.trace p
    have h := det_bound _ hH ht
    have h' : 54 * F.det p ^ 2 ≤ F.n2 p ^ 3 := by simpa [det, n2] using h
    have e : (r p / c) ^ 2 = F.n2 p ^ 3 / 54 := by
      simp only [hr, hc]
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (F.n2_nn p), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 6)]
      ring
    have h2 : |F.det p| ^ 2 ≤ (r p / c) ^ 2 := by
      rw [sq_abs, e]; linarith
    exact (sq_le_sq₀ (abs_nonneg _) (div_nonneg (mul_nonneg (F.n2_nn p) (Real.sqrt_nonneg _)) c0.le)).1 h2
  have ir : Integrable r := rc.integrable_of_hasCompactSupport rs
  have dI : |∫ p, F.det p| ≤ J / c := by
    have h := norm_integral_le_of_norm_le (μ := (volume : Measure R3)) (f := F.det) (ir.div_const c)
      (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using pt p)
    rwa [Real.norm_eq_abs, integral_div, ← hJ] at h
  have h1 : J ^ 2 ≤ F.E * ∫ p, F.n2 p ^ 2 := by
    have h := int_cs s (fun p => F.n2 p) sc F.n2_smooth.continuous ss F.n2_supp (fun p => Real.sqrt_nonneg _)
      F.n2_nn
    have e1 : (fun p => s p * F.n2 p) = r := funext fun p => by simp only [hs, hr]; ring
    have e2 : (fun p => s p ^ 2) = F.n2 := funext fun p => Real.sq_sqrt (F.n2_nn p)
    rw [e1, e2] at h
    exact h
  have h2 : (∫ p, F.n2 p ^ 2) ^ 2 ≤ F.E * ∫ p, F.n2 p ^ 3 := by
    have rs2 : Continuous r := rc
    have h := int_cs s r sc rs2 ss rs (fun p => Real.sqrt_nonneg _)
      fun p => mul_nonneg (F.n2_nn p) (Real.sqrt_nonneg _)
    have e1 : (fun p => s p * r p) = fun p => F.n2 p ^ 2 := funext fun p => by
      simp only [hs, hr]
      have := Real.mul_self_sqrt (F.n2_nn p)
      calc Real.sqrt (F.n2 p) * (F.n2 p * Real.sqrt (F.n2 p))
          = F.n2 p * (Real.sqrt (F.n2 p) * Real.sqrt (F.n2 p)) := by ring
        _ = F.n2 p ^ 2 := by rw [this]; ring
    have e2 : (fun p => s p ^ 2) = F.n2 := funext fun p => Real.sq_sqrt (F.n2_nn p)
    have e3 : (fun p => r p ^ 2) = fun p => F.n2 p ^ 3 := funext fun p => by
      simp only [hr]; rw [mul_pow, Real.sq_sqrt (F.n2_nn p)]; ring
    rw [e1, e2, e3] at h
    exact h
  have E0 : 0 ≤ F.E := integral_nonneg F.n2_nn
  have J4 : J ^ 4 ≤ F.E ^ 3 * (64 / 27 * F.D ^ 3) := by
    calc J ^ 4 = (J ^ 2) ^ 2 := by ring
      _ ≤ (F.E * ∫ p, F.n2 p ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = F.E ^ 2 * (∫ p, F.n2 p ^ 2) ^ 2 := by ring
      _ ≤ F.E ^ 2 * (F.E * ∫ p, F.n2 p ^ 3) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = F.E ^ 3 * ∫ p, F.n2 p ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left F.sobolev (pow_nonneg E0 3)
  have c4 : c ^ 4 = 2916 := by
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    rw [hc, mul_pow, show Real.sqrt 6 ^ 4 = (Real.sqrt 6 ^ 2) ^ 2 by ring, h6]
    norm_num
  calc (4 * |∫ p, F.det p|) ^ 4 ≤ (4 * (J / c)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left dI (by norm_num)) 4
    _ = 256 * J ^ 4 / 2916 := by rw [mul_pow, div_pow, c4]; ring
    _ ≤ 256 * (F.E ^ 3 * (64 / 27 * F.D ^ 3)) / 2916 := by gcongr
    _ = 4096 / 19683 * F.E ^ 3 * F.D ^ 3 := by ring

theorem absorb {ν : ℝ} (hν : 0 < ν) :
    -(2 * ν) * F.D + 4 * |∫ p, F.det p| ≤ 2 * F.E ^ 3 / (729 * ν ^ 3) := by
  have E0 : 0 ≤ F.E := integral_nonneg F.n2_nn
  have D0 : 0 ≤ F.D := add_nonneg (add_nonneg (integral_nonneg (F.m_nn _)) (integral_nonneg (F.m_nn _)))
    (integral_nonneg (F.m_nn _))
  set y : ℝ := 4 * |∫ p, F.det p| with hy
  have y0 : 0 ≤ y := by positivity
  set x : ℝ := Real.sqrt (Real.sqrt F.D) with hx
  set a : ℝ := Real.sqrt (Real.sqrt (4096 / 19683 * F.E ^ 3)) with ha
  have root : ∀ z : ℝ, 0 ≤ z → Real.sqrt (Real.sqrt z) ^ 4 = z := fun z hz => by
    rw [show Real.sqrt (Real.sqrt z) ^ 4 = (Real.sqrt (Real.sqrt z) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hz]
  have x4 : x ^ 4 = F.D := root _ D0
  have a4 : a ^ 4 = 4096 / 19683 * F.E ^ 3 := root _ (mul_nonneg (by norm_num) (pow_nonneg E0 3))
  have x0 : 0 ≤ x := Real.sqrt_nonneg _
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have le : y ≤ a * x ^ 3 := by
    have h := F.det_fourth
    rw [← hy] at h
    have h' : y ^ 4 ≤ (a * x ^ 3) ^ 4 := by
      rw [mul_pow a, a4, show (x ^ 3) ^ 4 = (x ^ 4) ^ 3 by ring, x4]
      exact h
    exact (pow_le_pow_iff_left₀ y0 (mul_nonneg a0 (pow_nonneg x0 3)) (by norm_num)).1 h'
  set t : ℝ := 3 * a / (8 * ν) with ht
  have at' : a = 8 * ν * t / 3 := by rw [ht]; field_simp
  have young : a * x ^ 3 ≤ 2 * ν * x ^ 4 + 2 / 3 * ν * t ^ 4 := by
    have t0 : 0 ≤ t := by rw [ht]; positivity
    have h : 0 ≤ (x - t) ^ 2 * (3 * x ^ 2 + 2 * t * x + t ^ 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    rw [at']
    nlinarith [mul_nonneg hν.le h]
  have val : 2 / 3 * ν * t ^ 4 = 2 * F.E ^ 3 / (729 * ν ^ 3) := by
    have e : t ^ 4 = 81 * a ^ 4 / (4096 * ν ^ 4) := by rw [ht]; field_simp; ring
    rw [e, a4]
    field_simp
    ring
  rw [← x4]
  linarith

end Field3

theorem barrier {G : ℝ → ℝ} {k B G0 T : ℝ} (hk : 0 ≤ k) (hT : 0 ≤ T) (hG0 : 0 < G0)
    (hc : ContinuousOn G (Icc 0 T)) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ G t)
    (hfeed : ∀ t ∈ Icc 0 T, G t ≤ G0 + ∫ s in (0:ℝ)..t, k * G s ^ 3)
    (hmass : ∀ t ∈ Icc 0 T, ∫ s in (0:ℝ)..t, G s ≤ B) (hsmall : k * G0 * B < 1) :
    ∀ t ∈ Icc 0 T, G t ≤ G0 / (1 - k * G0 * B) := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  set g : ℝ → ℝ := fun s => G (max 0 (min s T)) with hg
  have gc : Continuous g := hc.comp_continuous (by fun_prop) fun s =>
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have gG : ∀ s ∈ Icc 0 T, g s = G s := fun s hs => by
    simp only [hg]; rw [min_eq_left hs.2, max_eq_right hs.1]
  have g0 : ∀ s, 0 ≤ g s := fun s => hnn _ ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have same : ∀ t ∈ Icc 0 T, ∀ f : ℝ → ℝ, ∫ s in (0:ℝ)..t, f (G s) = ∫ s in (0:ℝ)..t, f (g s) := by
    intro t ht f
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le ht.1] at hs
    show f (G s) = f (g s)
    rw [gG s ⟨hs.1, hs.2.trans ht.2⟩]
  set P : ℝ → ℝ := fun t => G0 + ∫ s in (0:ℝ)..t, k * g s ^ 3 with hP
  set M : ℝ → ℝ := fun t => ∫ s in (0:ℝ)..t, g s with hM
  have fc : Continuous fun s => k * g s ^ 3 := continuous_const.mul (gc.pow 3)
  have dP : ∀ t, HasDerivAt P (k * g t ^ 3) t := fun t =>
    (intervalIntegral.integral_hasDerivAt_right (fc.intervalIntegrable _ _)
      (fc.stronglyMeasurableAtFilter _ _) fc.continuousAt).const_add G0
  have dM : ∀ t, HasDerivAt M (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _)
      (gc.stronglyMeasurableAtFilter _ _) gc.continuousAt
  have PG : ∀ t, 0 ≤ t → G0 ≤ P t := fun t ht => by
    have : 0 ≤ ∫ s in (0:ℝ)..t, k * g s ^ 3 :=
      intervalIntegral.integral_nonneg ht fun s _ => mul_nonneg hk (pow_nonneg (g0 s) 3)
    simp only [hP]; linarith
  have gP : ∀ t ∈ Icc 0 T, g t ≤ P t := fun t ht => by
    have h := hfeed t ht
    have e := same t ht (fun y => k * y ^ 3)
    rw [e] at h
    rw [gG t ht]; exact h
  have mono : MonotoneOn (fun t => (P t)⁻¹ + k * M t) (Icc 0 T) := by
    have d : ∀ t ∈ Icc 0 T, HasDerivAt (fun t => (P t)⁻¹ + k * M t) (-(k * g t ^ 3) / P t ^ 2 + k * g t) t := by
      intro t ht
      have p0 : 0 < P t := lt_of_lt_of_le hG0 (PG t ht.1)
      exact ((dP t).inv p0.ne').add ((dM t).const_mul k)
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have htI := interior_subset ht
    have p0 : 0 < P t := lt_of_lt_of_le hG0 (PG t htI.1)
    have h1 : g t ^ 2 ≤ P t ^ 2 := pow_le_pow_left₀ (g0 t) (gP t htI) 2
    have h2 : k * g t ^ 3 / P t ^ 2 ≤ k * g t := by
      rw [div_le_iff₀ (pow_pos p0 2)]
      have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hk (g0 t))
      nlinarith
    rw [neg_div]
    linarith
  intro t ht
  have p0 : 0 < P t := lt_of_lt_of_le hG0 (PG t ht.1)
  have m := mono h0 ht ht.1
  have P00 : P 0 = G0 := by simp [hP]
  have M00 : M 0 = 0 := by simp [hM]
  simp only [P00, M00, mul_zero, add_zero] at m
  have MB : M t ≤ B := by
    have h := hmass t ht
    have e := same t ht (fun y => y)
    rw [e] at h
    exact h
  have den : 0 < 1 - k * G0 * B := by linarith
  have h3 : G0⁻¹ - k * B ≤ (P t)⁻¹ := by
    have := mul_le_mul_of_nonneg_left MB hk
    linarith
  have h4 : P t ≤ G0 / (1 - k * G0 * B) := by
    have e : G0⁻¹ - k * B = (1 - k * G0 * B) / G0 := by field_simp
    rw [e] at h3
    have := inv_anti₀ (div_pos den hG0) h3
    rwa [inv_inv, inv_div] at this
  rw [← gG t ht]
  exact (gP t ht).trans h4

end Jacobs.Geometry.Strain

#print axioms Jacobs.Geometry.Strain.det_bound
#print axioms Jacobs.Geometry.Strain.gagliardo_one
#print axioms Jacobs.Geometry.Strain.Field3.sobolev
#print axioms Jacobs.Geometry.Strain.Field3.det_fourth
#print axioms Jacobs.Geometry.Strain.Field3.absorb
#print axioms Jacobs.Geometry.Strain.barrier
