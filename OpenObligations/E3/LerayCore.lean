import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Distribution.Sobolev

namespace S447NS

noncomputable def cplxLin : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℂ (Fin 3) where
  toFun x := (EuclideanSpace.equiv (ι := Fin 3) (𝕜 := ℂ)).symm (fun i => ((x i : ℝ) : ℂ))
  map_add' x y := by
    ext i
    simp [EuclideanSpace.equiv]
  map_smul' c x := by
    ext i
    simp [EuclideanSpace.equiv, Complex.real_smul]

noncomputable def cplx : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.toContinuousLinearMap cplxLin

noncomputable def bw (s : ℝ) : EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun x => (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)

noncomputable def projC (e v : EuclideanSpace ℂ (Fin 3)) : EuclideanSpace ℂ (Fin 3) :=
  v - (inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ)) • e

theorem projC_orth (e v : EuclideanSpace ℂ (Fin 3)) : inner ℂ e (projC e v) = 0 := by
  by_cases he : e = 0
  · subst he
    simp [projC]
  · have hn0 : (‖e‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr he
    have hD : ((‖e‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hn0)
    have h : inner ℂ e e = ((‖e‖ : ℝ) : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K e
    have hee : inner ℂ e e = ((‖e‖ ^ 2 : ℝ) : ℂ) := by
      rw [h]
      push_cast
      ring
    have h2 : inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ) * ((‖e‖ ^ 2 : ℝ) : ℂ) = inner ℂ e v := by
      exact div_mul_cancel₀ _ hD
    unfold projC
    rw [inner_sub_right, inner_smul_right, hee, h2, sub_self]

theorem projC_fix (e v : EuclideanSpace ℂ (Fin 3)) (h : inner ℂ e v = 0) : projC e v = v := by
  unfold projC
  rw [h]
  simp

theorem projC_idem (e v : EuclideanSpace ℂ (Fin 3)) : projC e (projC e v) = projC e v :=
  projC_fix e (projC e v) (projC_orth e v)

theorem projC_norm_le (e v : EuclideanSpace ℂ (Fin 3)) : ‖projC e v‖ ≤ ‖v‖ := by
  have horth : inner ℂ (projC e v) e = 0 := by
    rw [← inner_eq_zero_symm]
    exact projC_orth e v
  have hv : v = projC e v + (inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ)) • e := by
    unfold projC
    abel
  have hp : inner ℂ (projC e v) ((inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ)) • e) = 0 := by
    rw [inner_smul_right, horth, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (projC e v) _ hp
  rw [← hv] at hpyth
  by_contra hlt
  have hlt' : ‖v‖ < ‖projC e v‖ := not_le.mp hlt
  nlinarith [norm_nonneg v, norm_nonneg (projC e v), mul_self_nonneg ‖(inner ℂ e v / ((‖e‖ ^ 2 : ℝ) : ℂ)) • e‖, hpyth, hlt']

theorem projC_smul (e : EuclideanSpace ℂ (Fin 3)) (c : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    projC e (c • v) = c • projC e v := by
  simp [projC, inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

noncomputable def lerSymC (ξ : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℂ (Fin 3) :=
  projC (cplx ξ) v

noncomputable def lerOp (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 3) :=
  fun ξ => lerSymC ξ (f ξ)

end S447NS
