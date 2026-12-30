import Mathlib

set_option autoImplicit false
set_option linter.all false

open scoped BigOperators ComplexConjugate

noncomputable section

namespace Jacobs.Geometry.Pair

abbrev C3 := EuclideanSpace ℂ (Fin 3)

local notation "⟪" x ", " y "⟫" => inner ℂ x y

def pr (k v : C3) : C3 := v - (⟪k, v⟫ / ((‖k‖ : ℂ) ^ 2)) • k

def pairv (k a b : C3) : C3 := ⟪k, a⟫ • b + ⟪k, b⟫ • a

lemma pr_orth {k : C3} (hk : k ≠ 0) (v : C3) : ⟪k, pr k v⟫ = 0 := by
  have n : (‖k‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hk)
  unfold pr
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  field_simp
  simp

lemma pr_add (k v w : C3) : pr k (v + w) = pr k v + pr k w := by
  unfold pr; rw [inner_add_right, add_div, add_smul]; abel

lemma pr_smul (k v : C3) (c : ℂ) : pr k (c • v) = c • pr k v := by
  unfold pr; rw [inner_smul_right, smul_sub, smul_smul, mul_div_assoc]

def prL (k : C3) : C3 →L[ℂ] C3 :=
  ContinuousLinearMap.id ℂ C3 - (((1 : ℂ) / (‖k‖ : ℂ) ^ 2) • innerSL ℂ k).smulRight k

lemma prL_apply (k v : C3) : prL k v = pr k v := by
  unfold prL pr
  simp only [ContinuousLinearMap.coe_sub', Pi.sub_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul]
  rw [one_div, inv_mul_eq_div]

lemma inner_pr_self {k : C3} (hk : k ≠ 0) (v : C3) : ⟪pr k v, v⟫ = (‖pr k v‖ : ℂ) ^ 2 := by
  have o : ⟪pr k v, k⟫ = 0 := by
    have h := congrArg (starRingEnd ℂ) (pr_orth hk v)
    rwa [inner_conj_symm, map_zero] at h
  have e : v = pr k v + (⟪k, v⟫ / ((‖k‖ : ℂ) ^ 2)) • k := by unfold pr; abel
  have z : ⟪pr k v, v⟫ = ⟪pr k v, pr k v + (⟪k, v⟫ / ((‖k‖ : ℂ) ^ 2)) • k⟫ := congrArg (fun w => ⟪pr k v, w⟫) e
  rw [z, inner_add_right, inner_smul_right, o, mul_zero, add_zero]
  exact inner_self_eq_norm_sq_to_K _

lemma pr_le (k v : C3) : ‖pr k v‖ ≤ ‖v‖ := by
  by_cases hk : k = 0
  · have : pr k v = v := by unfold pr; rw [hk]; simp
    rw [this]
  have h := inner_pr_self hk v
  have c := norm_inner_le_norm (𝕜 := ℂ) (pr k v) v
  rw [h, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] at c
  rcases eq_or_lt_of_le (norm_nonneg (pr k v)) with z | z
  · rw [← z]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by rwa [sq] at c) z

lemma bessel2 {x y : C3} (hx : x ≠ 0) (hy : y ≠ 0) (o : ⟪x, y⟫ = 0) (a : C3) :
    (‖⟪x, a⟫‖ / ‖x‖) ^ 2 + (‖⟪y, a⟫‖ / ‖y‖) ^ 2 ≤ ‖a‖ ^ 2 := by
  have nx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have ny : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have o' : ⟪y, x⟫ = 0 := by
    have h := congrArg (starRingEnd ℂ) o
    rwa [inner_conj_symm, map_zero] at h
  set X : C3 := ((‖x‖ : ℂ)⁻¹) • x with hX
  set Y : C3 := ((‖y‖ : ℂ)⁻¹) • y with hY
  have on : Orthonormal ℂ ![X, Y] := by
    refine ⟨fun i => ?_, fun i j h => ?_⟩
    · fin_cases i
      · show ‖X‖ = 1
        rw [hX, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ nx]
      · show ‖Y‖ = 1
        rw [hY, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ ny]
    · fin_cases i <;> fin_cases j
      · exact absurd rfl h
      · show ⟪X, Y⟫ = 0
        rw [hX, hY, inner_smul_left, inner_smul_right, o, mul_zero, mul_zero]
      · show ⟪Y, X⟫ = 0
        rw [hX, hY, inner_smul_left, inner_smul_right, o', mul_zero, mul_zero]
      · exact absurd rfl h
  have b := on.sum_inner_products_le (x := a) (s := Finset.univ)
  rw [Fin.sum_univ_two] at b
  have ex : ‖⟪X, a⟫‖ = ‖⟪x, a⟫‖ / ‖x‖ := by
    rw [hX, inner_smul_left, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_eq_div]
  have ey : ‖⟪Y, a⟫‖ = ‖⟪y, a⟫‖ / ‖y‖ := by
    rw [hY, inner_smul_left, norm_mul, RCLike.norm_conj, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_eq_div]
  simpa [ex, ey] using b

theorem sym_le {k : C3} (hk : k ≠ 0) (a b : C3) : ‖pr k (pairv k a b)‖ ≤ ‖k‖ * ‖a‖ * ‖b‖ := by
  set P := pr k (pairv k a b) with hP
  by_cases h0 : P = 0
  · rw [h0, norm_zero]; positivity
  have o : ⟪k, P⟫ = 0 := pr_orth hk _
  have self : ⟪P, pairv k a b⟫ = (‖P‖ : ℂ) ^ 2 := inner_pr_self hk _
  have nk : 0 < ‖k‖ := norm_pos_iff.2 hk
  have nP : 0 < ‖P‖ := norm_pos_iff.2 h0
  have A := bessel2 hk h0 o a
  have B := bessel2 hk h0 o b
  set a1 := ‖⟪k, a⟫‖ / ‖k‖ with ha1
  set a2 := ‖⟪P, a⟫‖ / ‖P‖ with ha2
  set b1 := ‖⟪k, b⟫‖ / ‖k‖ with hb1
  set b2 := ‖⟪P, b⟫‖ / ‖P‖ with hb2
  have a10 : 0 ≤ a1 := by positivity
  have a20 : 0 ≤ a2 := by positivity
  have b10 : 0 ≤ b1 := by positivity
  have b20 : 0 ≤ b2 := by positivity
  have cs : a1 * b2 + a2 * b1 ≤ ‖a‖ * ‖b‖ := by
    have l : (a1 * b2 + a2 * b1) ^ 2 ≤ (‖a‖ * ‖b‖) ^ 2 := by
      have m := mul_le_mul A (show b2 ^ 2 + b1 ^ 2 ≤ ‖b‖ ^ 2 by linarith) (by positivity) (by positivity)
      rw [mul_pow]
      nlinarith [sq_nonneg (a1 * b1 - a2 * b2)]
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 l
  have t : ‖P‖ ^ 2 ≤ ‖⟪k, a⟫‖ * ‖⟪P, b⟫‖ + ‖⟪k, b⟫‖ * ‖⟪P, a⟫‖ := by
    have h := congrArg (fun z : ℂ => ‖z‖) self
    simp only [norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg P)] at h
    rw [← h]
    unfold pairv
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul]
  have e1 : ‖⟪k, a⟫‖ = a1 * ‖k‖ := by rw [ha1]; field_simp
  have e2 : ‖⟪P, a⟫‖ = a2 * ‖P‖ := by rw [ha2]; field_simp
  have e3 : ‖⟪k, b⟫‖ = b1 * ‖k‖ := by rw [hb1]; field_simp
  have e4 : ‖⟪P, b⟫‖ = b2 * ‖P‖ := by rw [hb2]; field_simp
  rw [e1, e2, e3, e4] at t
  have f : ‖P‖ * ‖P‖ ≤ ‖P‖ * (‖k‖ * (a1 * b2 + a2 * b1)) := by nlinarith
  have g := le_of_mul_le_mul_left f nP
  refine g.trans ?_
  have := mul_le_mul_of_nonneg_left cs nk.le
  nlinarith

set_option maxHeartbeats 1600000 in

theorem frame_le {e w a b : C3} {P Q σ r s : ℝ} (ee : ⟪e, e⟫ = 1) (ww : ⟪w, w⟫ = 1) (ew : ⟪e, w⟫ = 0)
    (σ0 : 0 < σ) (Q0 : 0 ≤ Q) (PQ : Q ≤ P) (r0 : 0 < r) (s0 : 0 < s) (hr : r ^ 2 = P ^ 2 + σ ^ 2)
    (hs : s ^ 2 = Q ^ 2 + σ ^ 2) (ha : (P : ℂ) * ⟪e, a⟫ + (σ : ℂ) * ⟪w, a⟫ = 0)
    (hb : (Q : ℂ) * ⟪e, b⟫ - (σ : ℂ) * ⟪w, b⟫ = 0) :
    ‖pr e (pairv e a b)‖ ≤ σ / s * ‖a‖ * ‖b‖ := by
  have we : ⟪w, e⟫ = 0 := by
    have h := congrArg (starRingEnd ℂ) ew
    rwa [inner_conj_symm, map_zero] at h
  have ne : ‖e‖ = 1 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) e
    rw [ee] at h
    simp only [RCLike.one_re] at h
    nlinarith [norm_nonneg e]
  have nw : ‖w‖ = 1 := by
    have h := inner_self_eq_norm_sq (𝕜 := ℂ) w
    rw [ww] at h
    simp only [RCLike.one_re] at h
    nlinarith [norm_nonneg w]
  have σc : (σ : ℂ) ≠ 0 := by exact_mod_cast σ0.ne'
  obtain ⟨x, hx⟩ : ∃ x, x = ⟪e, a⟫ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = ⟪e, b⟫ := ⟨_, rfl⟩
  rw [← hx] at ha
  rw [← hy] at hb
  have wa : ⟪w, a⟫ = -((P : ℂ) / σ) * x := by
    field_simp
    linear_combination ha
  have wb : ⟪w, b⟫ = ((Q : ℂ) / σ) * y := by
    field_simp
    linear_combination -hb
  obtain ⟨an, han⟩ : ∃ an : C3, an = a - x • e - ⟪w, a⟫ • w := ⟨_, rfl⟩
  obtain ⟨bn, hbn⟩ : ∃ bn : C3, bn = b - y • e - ⟪w, b⟫ • w := ⟨_, rfl⟩
  have ea : ⟪e, an⟫ = 0 := by
    rw [han, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, ee, ew, ← hx]; ring
  have eb : ⟪e, bn⟫ = 0 := by
    rw [hbn, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, ee, ew, ← hy]; ring
  have wan : ⟪w, an⟫ = 0 := by
    rw [han, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, we, ww]; ring
  have wbn : ⟪w, bn⟫ = 0 := by
    rw [hbn, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, we, ww]; ring
  have split : ∀ (v vn : C3) (α β : ℂ), v = α • e + β • w + vn → ⟪e, vn⟫ = 0 → ⟪w, vn⟫ = 0 →
      ‖v‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 + ‖vn‖ ^ 2 := by
    intro v vn α β hv h1 h2
    have o1 : ⟪α • e + β • w, vn⟫ = 0 := by
      rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; ring
    have o2 : ⟪α • e, β • w⟫ = 0 := by rw [inner_smul_left, inner_smul_right, ew]; ring
    have z1 := norm_add_sq (𝕜 := ℂ) (α • e + β • w) vn
    have z2 := norm_add_sq (𝕜 := ℂ) (α • e) (β • w)
    rw [o1] at z1
    rw [o2] at z2
    simp only [map_zero, mul_zero, add_zero] at z1 z2
    rw [hv, z1, z2, norm_smul, norm_smul, ne, nw, mul_one, mul_one]
  have na := split a an x ⟪w, a⟫ (by rw [han]; abel) ea wan
  have nb := split b bn y ⟪w, b⟫ (by rw [hbn]; abel) eb wbn
  have nwa : ‖⟪w, a⟫‖ = P / σ * ‖x‖ := by
    rw [wa, norm_mul, norm_neg, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg σ0.le,
      Real.norm_of_nonneg (Q0.trans PQ)]
  have nwb : ‖⟪w, b⟫‖ = Q / σ * ‖y‖ := by
    rw [wb, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg σ0.le,
      Real.norm_of_nonneg Q0]
  have pe : ∀ v : C3, pr e v = v - ⟪e, v⟫ • e := fun v => by
    unfold pr; rw [ne]; simp
  have across : pr e (pairv e a b) = (x * ⟪w, b⟫ + y * ⟪w, a⟫) • w + (x • bn + y • an) := by
    have pa : pr e a = ⟪w, a⟫ • w + an := by rw [pe, han, ← hx]; abel
    have pb : pr e b = ⟪w, b⟫ • w + bn := by rw [pe, hbn, ← hy]; abel
    unfold pairv
    rw [← hx, ← hy, pr_add, pr_smul, pr_smul, pa, pb, smul_add, smul_add, smul_smul, smul_smul, add_smul]
    abel
  have coef : x * ⟪w, b⟫ + y * ⟪w, a⟫ = -(((P - Q : ℝ) : ℂ) / σ) * (x * y) := by
    rw [wa, wb]; push_cast; ring
  have ncoef : ‖x * ⟪w, b⟫ + y * ⟪w, a⟫‖ = (P - Q) / σ * (‖x‖ * ‖y‖) := by
    rw [coef, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg σ0.le, Real.norm_of_nonneg (sub_nonneg.2 PQ)]
  have orth : ⟪w, x • bn + y • an⟫ = 0 := by
    rw [inner_add_right, inner_smul_right, inner_smul_right, wbn, wan]; ring
  have total : ‖pr e (pairv e a b)‖ ^ 2 = ((P - Q) / σ * (‖x‖ * ‖y‖)) ^ 2 + ‖x • bn + y • an‖ ^ 2 := by
    have o : ⟪(x * ⟪w, b⟫ + y * ⟪w, a⟫) • w, x • bn + y • an⟫ = 0 := by
      rw [inner_smul_left, orth, mul_zero]
    have z := norm_add_sq (𝕜 := ℂ) ((x * ⟪w, b⟫ + y * ⟪w, a⟫) • w) (x • bn + y • an)
    rw [o] at z
    simp only [map_zero, mul_zero, add_zero] at z
    rw [across, z, norm_smul, nw, mul_one, ncoef]
  have tri : ‖x • bn + y • an‖ ≤ ‖x‖ * ‖bn‖ + ‖y‖ * ‖an‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_); rw [norm_smul, norm_smul]
  obtain ⟨X, hX⟩ : ∃ X, X = ‖x‖ * r / σ := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ‖y‖ * s / σ := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ‖an‖ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ‖bn‖ := ⟨_, rfl⟩
  rw [← hA] at na
  rw [← hB] at nb
  have X0 : 0 ≤ X := by rw [hX]; positivity
  have Y0 : 0 ≤ Y := by rw [hY]; positivity
  have A0 : 0 ≤ A := by rw [hA]; exact norm_nonneg _
  have B0 : 0 ≤ B := by rw [hB]; exact norm_nonneg _
  have na' : ‖a‖ ^ 2 = X ^ 2 + A ^ 2 := by
    rw [na, nwa, hX]; field_simp; rw [hr]; ring
  have nb' : ‖b‖ ^ 2 = Y ^ 2 + B ^ 2 := by
    rw [nb, nwb, hY]; field_simp; rw [hs]; ring
  have xe : ‖x‖ = X * σ / r := by rw [hX]; field_simp
  have ye : ‖y‖ = Y * σ / s := by rw [hY]; field_simp
  obtain ⟨d, hd⟩ : ∃ d, d = (P - Q) / r := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = s / r := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  rw [← hA, ← hB] at tri
  have sr : s ≤ r := by
    refine (pow_le_pow_iff_left₀ s0.le r0.le two_ne_zero).1 ?_
    rw [hr, hs]; nlinarith
  have t1 : t ≤ 1 := by rw [ht]; exact (div_le_one r0).2 sr
  have dt : d ^ 2 + t ^ 2 ≤ 1 := by
    rw [hd, ht, div_pow, div_pow, ← add_div, div_le_one (by positivity), hs, hr]
    nlinarith [mul_le_mul_of_nonneg_left PQ Q0]
  have key : d ^ 2 * (X ^ 2 * Y ^ 2) + (t * (X * B) + Y * A) ^ 2 ≤ (X ^ 2 + A ^ 2) * (Y ^ 2 + B ^ 2) := by
    have h1 : 0 ≤ (1 - d ^ 2 - t ^ 2) * (X ^ 2 * Y ^ 2) := mul_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ (1 - t ^ 2) * (X ^ 2 * B ^ 2) :=
      mul_nonneg (by nlinarith [mul_le_mul t1 t1 t0 zero_le_one]) (by positivity)
    nlinarith [sq_nonneg (t * X * Y - A * B), h1, h2]
  have sq : ‖pr e (pairv e a b)‖ ^ 2 ≤ (σ / s * ‖a‖ * ‖b‖) ^ 2 := by
    have c0 : 0 ≤ (P - Q) / σ * (‖x‖ * ‖y‖) := mul_nonneg (div_nonneg (sub_nonneg.2 PQ) σ0.le) (by positivity)
    have m := pow_le_pow_left₀ (norm_nonneg _) tri 2
    have e1 : (P - Q) / σ * (‖x‖ * ‖y‖) = σ / s * (d * (X * Y)) := by
      rw [xe, ye, hd]; field_simp
    have e2 : ‖x‖ * B + ‖y‖ * A = σ / s * (t * (X * B) + Y * A) := by
      rw [xe, ye, ht]; field_simp
    have e3 : (σ / s * ‖a‖ * ‖b‖) ^ 2 = (σ / s) ^ 2 * ((X ^ 2 + A ^ 2) * (Y ^ 2 + B ^ 2)) := by
      rw [mul_pow, mul_pow, na', nb']; ring
    rw [total, e3]
    rw [e2] at m
    rw [e1]
    have k2 := mul_le_mul_of_nonneg_left key (sq_nonneg (σ / s))
    nlinarith [m, k2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 sq

structure RealPair (p q : C3) (R S D : ℝ) : Prop where
  pp : ⟪p, p⟫ = (R : ℂ)
  qq : ⟪q, q⟫ = (S : ℂ)
  pq : ⟪p, q⟫ = (D : ℂ)
  qp : ⟪q, p⟫ = (D : ℂ)

lemma sq_of_self {p : C3} {R : ℝ} (h : ⟪p, p⟫ = (R : ℂ)) : ‖p‖ ^ 2 = R := by
  have e := inner_self_eq_norm_sq (𝕜 := ℂ) p
  rw [h] at e
  simpa using e.symm

lemma sum_sq {p q : C3} {R S D : ℝ} (h : RealPair p q R S D) : ‖p + q‖ ^ 2 = R + S + 2 * D := by
  refine sq_of_self ?_
  rw [inner_add_left, inner_add_right, inner_add_right, h.pp, h.pq, h.qp, h.qq]
  push_cast; ring

lemma pr_scale (e v : C3) {h : ℝ} (hh : h ≠ 0) : pr ((h : ℂ) • e) v = pr e v := by
  have hc : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  unfold pr
  rw [inner_smul_left, Complex.conj_ofReal, norm_smul, smul_smul, Complex.norm_real, Real.norm_eq_abs]
  congr 2
  have e2 : (((|h| * ‖e‖ : ℝ)) : ℂ) ^ 2 = (h : ℂ) ^ 2 * (‖e‖ : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, mul_pow, sq_abs]; push_cast; ring
  rw [e2]
  field_simp

theorem leg_le {p q a b : C3} {R S D : ℝ} (h : RealPair p q R S D) (S0 : 0 < S) (RS : S ≤ R) (SD : 0 ≤ S + D)
    (k0 : p + q ≠ 0) (ha : ⟪p, a⟫ = 0) (hb : ⟪q, b⟫ = 0) :
    ‖pr (p + q) (pairv (p + q) a b)‖ ≤ Real.sqrt ((R * S - D ^ 2) / S) * ‖a‖ * ‖b‖ := by
  set k := p + q with hk
  set n := ‖k‖ with hn
  have n0 : 0 < n := norm_pos_iff.2 k0
  have n2 : n ^ 2 = R + S + 2 * D := sum_sq h
  have RD : 0 < R + D := by
    rcases lt_or_ge 0 (R + D) with c | c
    · exact c
    have : n ^ 2 ≤ 0 := by rw [n2]; linarith
    nlinarith
  obtain ⟨e, he⟩ : ∃ e : C3, e = ((n : ℂ)⁻¹) • k := ⟨_, rfl⟩
  have nc : (n : ℂ) ≠ 0 := by exact_mod_cast n0.ne'
  have ke : k = (n : ℂ) • e := by rw [he, smul_smul, mul_inv_cancel₀ nc, one_smul]
  set P := (R + D) / n with hP
  set Q := (S + D) / n with hQ
  have P0 : 0 < P := div_pos RD n0
  have Q0 : 0 ≤ Q := div_nonneg SD n0.le
  have PQ : Q ≤ P := div_le_div_of_nonneg_right (by linarith) n0.le
  have PQn : P + Q = n := by
    rw [hP, hQ, ← add_div, div_eq_iff n0.ne', ← sq, n2]; ring
  have kk : ⟪k, k⟫ = ((n ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, ← hn, Complex.ofReal_pow]; rfl
  have kp : ⟪k, p⟫ = ((R + D : ℝ) : ℂ) := by rw [hk, inner_add_left, h.pp, h.qp]; push_cast; ring
  have ee : ⟪e, e⟫ = 1 := by
    rw [he, inner_smul_left, inner_smul_right, kk, map_inv₀, Complex.conj_ofReal]; push_cast; field_simp
  have ep : ⟪e, p⟫ = (P : ℂ) := by
    rw [he, inner_smul_left, kp, map_inv₀, Complex.conj_ofReal, hP]; push_cast; ring
  have pe : ⟪p, e⟫ = (P : ℂ) := by
    have z := congrArg (starRingEnd ℂ) ep
    rwa [inner_conj_symm, Complex.conj_ofReal] at z
  have gram : 0 ≤ R * S - D ^ 2 := by
    have c := norm_inner_le_norm (𝕜 := ℂ) p q
    rw [h.pq, Complex.norm_real, Real.norm_eq_abs] at c
    have c2 := pow_le_pow_left₀ (abs_nonneg D) c 2
    rw [sq_abs, mul_pow, sq_of_self h.pp, sq_of_self h.qq] at c2
    linarith
  set σ := Real.sqrt (R * S - D ^ 2) / n with hσ
  have σ0' : 0 ≤ σ := by positivity
  have σ2 : σ ^ 2 = R - P ^ 2 := by
    rw [hσ, hP, div_pow, div_pow, Real.sq_sqrt gram, eq_sub_iff_add_eq, ← add_div, div_eq_iff (by positivity), n2]
    ring
  have s2 : S = Q ^ 2 + σ ^ 2 := by
    have : Q = n - P := by linarith
    rw [σ2, this]
    have np : n * P = R + D := by rw [hP]; field_simp
    nlinarith
  have vv : ⟪p - (P : ℂ) • e, p - (P : ℂ) • e⟫ = ((σ ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_smul_right, h.pp, pe, ep, ee, Complex.conj_ofReal, σ2]
    push_cast; ring
  have qe : q = ((Q : ℂ)) • e - (p - (P : ℂ) • e) := by
    have : q = k - p := by rw [hk]; abel
    rw [this, ke, ← PQn]
    push_cast
    rw [add_smul]; abel
  set S' := Real.sqrt S with hS'
  have S'0 : 0 < S' := Real.sqrt_pos.2 S0
  have goal : ‖pr e (pairv e a b)‖ ≤ σ / S' * ‖a‖ * ‖b‖ := by
    rcases eq_or_lt_of_le σ0' with z | σ0
    · have v0 : p - (P : ℂ) • e = 0 := by
        have := sq_of_self vv
        rw [← z] at this
        have : ‖p - (P : ℂ) • e‖ = 0 := by nlinarith [norm_nonneg (p - (P : ℂ) • e)]
        exact norm_eq_zero.1 this
      have pP : p = (P : ℂ) • e := by rwa [sub_eq_zero] at v0
      have ea : ⟪e, a⟫ = 0 := by
        have t := ha
        rw [pP, inner_smul_left, Complex.conj_ofReal] at t
        exact (mul_eq_zero.1 t).resolve_left (by exact_mod_cast P0.ne')
      have Qne : Q ≠ 0 := by
        intro c
        rw [c, ← z] at s2
        linarith [show S = 0 by simpa using s2]
      have eb : ⟪e, b⟫ = 0 := by
        have t := hb
        rw [qe, v0, sub_zero, inner_smul_left, Complex.conj_ofReal] at t
        exact (mul_eq_zero.1 t).resolve_left (by exact_mod_cast Qne)
      have : pairv e a b = 0 := by unfold pairv; rw [ea, eb, zero_smul, zero_smul, add_zero]
      rw [this]
      have : pr e 0 = 0 := by unfold pr; simp
      rw [this, norm_zero, ← z]; simp
    · set w : C3 := ((σ : ℂ)⁻¹) • (p - (P : ℂ) • e) with hw
      have σc : (σ : ℂ) ≠ 0 := by exact_mod_cast σ0.ne'
      have vw : p - (P : ℂ) • e = (σ : ℂ) • w := by rw [hw, smul_smul, mul_inv_cancel₀ σc, one_smul]
      have ww : ⟪w, w⟫ = 1 := by
        rw [hw, inner_smul_left, inner_smul_right, vv, map_inv₀, Complex.conj_ofReal]; push_cast; field_simp
      have ew : ⟪e, w⟫ = 0 := by
        rw [hw, inner_smul_right, inner_sub_right, inner_smul_right, ep, ee]; ring
      have pw : p = (P : ℂ) • e + (σ : ℂ) • w := by rw [← vw]; abel
      have qw : q = (Q : ℂ) • e - (σ : ℂ) • w := by rw [← vw]; exact qe
      have ha' : (P : ℂ) * ⟪e, a⟫ + (σ : ℂ) * ⟪w, a⟫ = 0 := by
        have t := ha
        rwa [pw, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal] at t
      have hb' : (Q : ℂ) * ⟪e, b⟫ - (σ : ℂ) * ⟪w, b⟫ = 0 := by
        have t := hb
        rwa [qw, inner_sub_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal] at t
      refine frame_le ee ww ew σ0 Q0 PQ (Real.sqrt_pos.2 (lt_of_lt_of_le S0 RS)) S'0 ?_ ?_ ha' hb'
      · rw [Real.sq_sqrt (le_of_lt (lt_of_lt_of_le S0 RS)), σ2]; ring
      · rw [hS', Real.sq_sqrt S0.le]; exact s2
  have back : pr k (pairv k a b) = (n : ℂ) • pr e (pairv e a b) := by
    have pv : pairv k a b = (n : ℂ) • pairv e a b := by
      unfold pairv
      rw [ke, inner_smul_left, inner_smul_left, Complex.conj_ofReal, smul_add, smul_smul, smul_smul]
    rw [pv, pr_smul]
    conv_lhs => rw [ke]
    rw [pr_scale _ _ n0.ne']
  rw [back, norm_smul, Complex.norm_real, Real.norm_of_nonneg n0.le]
  refine (mul_le_mul_of_nonneg_left goal n0.le).trans (le_of_eq ?_)
  have e1 : n * (σ / S') = Real.sqrt ((R * S - D ^ 2) / S) := by
    rw [Real.sqrt_div gram, ← hS', hσ]; field_simp
  rw [← e1]; ring

def Tp (p q a b : C3) : ℝ := ‖pr (p + q) (pairv (p + q) a b)‖ / ‖p + q‖

lemma Tp_nn (p q a b : C3) : 0 ≤ Tp p q a b := div_nonneg (norm_nonneg _) (norm_nonneg _)

lemma Tp_le (p q a b : C3) : Tp p q a b ≤ ‖a‖ * ‖b‖ := by
  unfold Tp
  by_cases h : p + q = 0
  · rw [h]; simp; positivity
  rw [div_le_iff₀ (norm_pos_iff.2 h)]
  refine (sym_le h a b).trans (le_of_eq (by ring))

lemma Tp_comm (p q a b : C3) : Tp p q a b = Tp q p b a := by
  unfold Tp pairv; rw [add_comm p q, add_comm (⟪q + p, a⟫ • b)]

set_option maxHeartbeats 1600000 in

theorem paired_core {p q a b bb : C3} {R S D n : ℝ} (h : RealPair p q R S D) (S0 : 0 < S) (RS : S ≤ R)
    (D0 : 0 ≤ D) (ha : ⟪p, a⟫ = 0) (hb : ⟪q, b⟫ = 0) (hbb : ⟪q, bb⟫ = 0) (nbb : ‖bb‖ = ‖b‖)
    (hn : n = ‖a‖ * ‖b‖) :
    (Tp p q a b + Tp p (-q) a bb) ^ 2 * (R * S) ≤ 4 / 27 * (2 * (R + S) * n) ^ 2 := by
  have R0 : 0 < R := lt_of_lt_of_le S0 RS
  have n0 : 0 ≤ n := by rw [hn]; positivity
  have h' : RealPair p (-q) R S (-D) := by
    refine ⟨h.pp, ?_, ?_, ?_⟩
    · rw [inner_neg_left, inner_neg_right, neg_neg, h.qq]
    · rw [inner_neg_right, h.pq]; push_cast; ring
    · rw [inner_neg_left, h.qp]; push_cast; ring
  have gram : D ^ 2 ≤ R * S := by
    have c := norm_inner_le_norm (𝕜 := ℂ) p q
    rw [h.pq, Complex.norm_real, Real.norm_eq_abs] at c
    have c2 := pow_le_pow_left₀ (abs_nonneg D) c 2
    rwa [sq_abs, mul_pow, sq_of_self h.pp, sq_of_self h.qq] at c2
  obtain ⟨N, hN⟩ : ∃ N, N = (R * S - D ^ 2) / S := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact div_nonneg (by linarith) S0.le
  have T1a : Tp p q a b ≤ n := by rw [hn]; exact Tp_le _ _ _ _
  have T2a : Tp p (-q) a bb ≤ n := by rw [hn, ← nbb]; exact Tp_le _ _ _ _

  have one : ∀ (q' b' : C3) (D' : ℝ), RealPair p q' R S D' → 0 ≤ S + D' → ⟪q', b'⟫ = 0 → ‖b'‖ = ‖b‖ →
      D' ^ 2 = D ^ 2 → Tp p q' a b' ^ 2 * (R + S + 2 * D') ≤ N * n ^ 2 := by
    intro q' b' D' g SD hb' nb' dd
    have s := sum_sq g
    by_cases k0 : p + q' = 0
    · have : Tp p q' a b' = 0 := by unfold Tp; rw [k0]; simp
      rw [this]; simp; positivity
    have l := leg_le g S0 RS SD k0 ha hb'
    rw [dd, ← hN, nb', mul_assoc, ← hn] at l
    have m := pow_le_pow_left₀ (norm_nonneg _) l 2
    rw [mul_pow, Real.sq_sqrt N0] at m
    have e : Tp p q' a b' ^ 2 * (R + S + 2 * D') = ‖pr (p + q') (pairv (p + q') a b')‖ ^ 2 := by
      unfold Tp; rw [← s, div_pow]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 k0))
    rw [e]; exact m
  have t1 := one q b D h (by linarith) hb rfl rfl
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = Tp p q a b := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = Tp p (-q) a bb := ⟨_, rfl⟩
  have T10 : 0 ≤ T1 := by rw [hT1]; exact Tp_nn _ _ _ _
  have T20 : 0 ≤ T2 := by rw [hT2]; exact Tp_nn _ _ _ _
  rw [← hT1] at T1a t1
  rw [← hT2] at T2a
  rw [← hT1, ← hT2]
  have H1 : 0 < R + S + 2 * D := by linarith
  have rs3 : 27 * (R ^ 2 * S) ≤ 4 * (R + S) ^ 3 := by
    nlinarith [mul_nonneg (sq_nonneg (R - 2 * S)) (by linarith : 0 ≤ 4 * R + S)]
  by_cases DS : D ≤ S
  · have t2 := one (-q) bb (-D) h' (by linarith) (by rw [inner_neg_left, hbb, neg_zero]) nbb (by ring)
    rw [← hT2] at t2
    have H2 : 0 ≤ R + S + 2 * -D := by linarith
    have main : (T1 + T2) ^ 2 * (R + S) ≤ 4 * R * n ^ 2 := by
      by_cases z : R + S + 2 * -D = 0
      · have e1 : R = S := by linarith
        have e2 : D = S := by linarith
        have N00 : N = 0 := by rw [hN, e1, e2]; field_simp; ring
        have a1 : T1 ^ 2 = 0 := by
          rw [N00, zero_mul] at t1
          exact le_antisymm (nonpos_of_mul_nonpos_left t1 H1) (sq_nonneg _)
        have a2 : T2 = 0 := by
          have k0 : p + -q = 0 := by
            have s := sum_sq h'
            rw [z] at s
            exact norm_eq_zero.1 (by nlinarith [norm_nonneg (p + -q)])
          rw [hT2]; unfold Tp; rw [k0]; simp
        have a3 : T1 = 0 := by nlinarith
        rw [a3, a2]; simp; positivity
      have H2' : 0 < R + S + 2 * -D := lt_of_le_of_ne H2 (Ne.symm z)
      set H := R + S + 2 * D with hH
      set K := R + S + 2 * -D with hK
      have x0 : 0 ≤ D ^ 2 := sq_nonneg D
      have xS : D ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ D0 DS 2
      have RSp : 0 < R + S := by linarith
      have HK : H * K = (R + S) ^ 2 - 4 * D ^ 2 := by rw [hH, hK]; ring
      have NS : N * S = R * S - D ^ 2 := by rw [hN]; exact div_mul_cancel₀ _ S0.ne'

      have sum1 : N * (R + S) ^ 2 ≤ R * (H * K) := by
        have z' : (N * (R + S) ^ 2) * S ≤ (R * (H * K)) * S := by
          have l : (N * (R + S) ^ 2) * S = (R * S - D ^ 2) * (R + S) ^ 2 := by rw [← NS]; ring
          rw [l, HK]
          nlinarith [mul_nonneg x0 (sq_nonneg (R - S))]
        exact le_of_mul_le_mul_right z' S0
      have A1 : (T1 ^ 2 + T2 ^ 2) * (R + S) ≤ 2 * R * n ^ 2 := by
        have u1 := mul_le_mul_of_nonneg_right t1 H2'.le
        have u2 := mul_le_mul_of_nonneg_right t2 H1.le
        have sm : (T1 ^ 2 + T2 ^ 2) * (H * K) ≤ N * n ^ 2 * (2 * (R + S)) := by
          have e : H + K = 2 * (R + S) := by rw [hH, hK]; ring
          have : (T1 ^ 2 + T2 ^ 2) * (H * K) = T1 ^ 2 * H * K + T2 ^ 2 * K * H := by ring
          rw [this, ← e, mul_add]
          linarith [u1, u2]
        have HK0 : 0 < H * K := mul_pos H1 H2'
        refine le_of_mul_le_mul_right ?_ HK0
        have v1 := mul_le_mul_of_nonneg_right sm RSp.le
        have v2 := mul_le_mul_of_nonneg_left sum1 (by positivity : (0:ℝ) ≤ 2 * n ^ 2)
        nlinarith only [v1, v2]
      have A2 : (T1 * T2) * (R + S) ≤ R * n ^ 2 := by
        have key : N ^ 2 * (R + S) ^ 2 ≤ R ^ 2 * (H * K) := by
          have poly : (R * S - D ^ 2) ^ 2 * (R + S) ^ 2 ≤ R ^ 2 * S ^ 2 * ((R + S) ^ 2 - 4 * D ^ 2) := by
            have b1 : D ^ 2 * (R + S) ^ 2 ≤ 2 * R * S * (R ^ 2 + S ^ 2) := by
              have b2 : S ^ 2 * (R + S) ^ 2 ≤ 2 * R * S * (R ^ 2 + S ^ 2) := by
                have c : S * (R + S) ^ 2 ≤ 2 * R * (R ^ 2 + S ^ 2) := by
                  nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S0.le RS 2) R0.le,
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ S0.le RS 2) S0.le,
                    mul_le_mul_of_nonneg_right RS (sq_nonneg R)]
                have := mul_le_mul_of_nonneg_left c S0.le
                nlinarith
              exact (mul_le_mul_of_nonneg_right xS (sq_nonneg _)).trans b2
            nlinarith [mul_le_mul_of_nonneg_left b1 x0]
          have z' : (N ^ 2 * (R + S) ^ 2) * S ^ 2 ≤ (R ^ 2 * (H * K)) * S ^ 2 := by
            have l : (N ^ 2 * (R + S) ^ 2) * S ^ 2 = (R * S - D ^ 2) ^ 2 * (R + S) ^ 2 := by rw [← NS]; ring
            rw [l, HK]
            nlinarith [poly]
          exact le_of_mul_le_mul_right z' (pow_pos S0 2)
        have m := mul_le_mul t1 t2 (mul_nonneg (sq_nonneg _) H2) (mul_nonneg N0 (sq_nonneg _))
        have sq : ((T1 * T2) * (R + S)) ^ 2 ≤ (R * n ^ 2) ^ 2 := by
          have HK0 : 0 < H * K := mul_pos H1 H2'
          refine le_of_mul_le_mul_right ?_ HK0
          have m1 : (T1 * T2) ^ 2 * (H * K) ≤ N ^ 2 * n ^ 4 := by
            have e1 : (T1 * T2) ^ 2 * (H * K) = (T1 ^ 2 * H) * (T2 ^ 2 * K) := by ring
            have e2 : N ^ 2 * n ^ 4 = (N * n ^ 2) * (N * n ^ 2) := by ring
            rw [e1, e2]; exact m
          have m2 := mul_le_mul_of_nonneg_right m1 (sq_nonneg (R + S))
          have m3 := mul_le_mul_of_nonneg_left key (pow_nonneg n0 4)
          nlinarith only [m2, m3]
        exact (pow_le_pow_iff_left₀ (mul_nonneg (mul_nonneg T10 T20) RSp.le)
          (mul_nonneg R0.le (sq_nonneg _)) two_ne_zero).1 sq
      nlinarith only [A1, A2]
    have RSp : 0 < R + S := by linarith
    refine le_of_mul_le_mul_right ?_ RSp
    have m := mul_le_mul_of_nonneg_right main (mul_nonneg R0.le S0.le)
    have r := mul_le_mul_of_nonneg_right rs3 (mul_nonneg (sq_nonneg n) RSp.le)
    have r' := mul_le_mul_of_nonneg_left rs3 (sq_nonneg n)
    nlinarith only [m, r, r']
  · have DS' : S < D := not_le.1 DS
    have g1 : T1 * (R + 2 * S) ≤ R * n := by
      have poly : (R * S - D ^ 2) * (R + 2 * S) ^ 2 ≤ R ^ 2 * S * (R + S + 2 * D) := by
        have a1 : R * S - D ^ 2 ≤ S * (R - S) := by
          nlinarith [pow_le_pow_left₀ S0.le DS'.le 2]
        have a2 : R ^ 2 * S * (R + 3 * S) ≤ R ^ 2 * S * (R + S + 2 * D) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have a3 : (R - S) * (R + 2 * S) ^ 2 ≤ R ^ 2 * (R + 3 * S) := by
          nlinarith [pow_pos S0 3]
        have a4 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (R + 2 * S))
        have a5 := mul_le_mul_of_nonneg_left a3 S0.le
        nlinarith only [a2, a4, a5]
      have NS : N * S = R * S - D ^ 2 := by rw [hN]; exact div_mul_cancel₀ _ S0.ne'
      have key : N * (R + 2 * S) ^ 2 ≤ R ^ 2 * (R + S + 2 * D) := by
        have z' : (N * (R + 2 * S) ^ 2) * S ≤ (R ^ 2 * (R + S + 2 * D)) * S := by
          have l : (N * (R + 2 * S) ^ 2) * S = (R * S - D ^ 2) * (R + 2 * S) ^ 2 := by rw [← NS]; ring
          rw [l]; nlinarith [poly]
        exact le_of_mul_le_mul_right z' S0
      have sq : (T1 * (R + 2 * S)) ^ 2 ≤ (R * n) ^ 2 := by
        refine le_of_mul_le_mul_right ?_ H1
        have m1 := mul_le_mul_of_nonneg_right t1 (sq_nonneg (R + 2 * S))
        have m2 := mul_le_mul_of_nonneg_left key (sq_nonneg n)
        nlinarith only [m1, m2]
      exact (pow_le_pow_iff_left₀ (mul_nonneg T10 (by linarith)) (mul_nonneg R0.le n0) two_ne_zero).1 sq
    have g2 : (T1 + T2) * (R + 2 * S) ≤ 2 * (R + S) * n := by
      have := mul_le_mul_of_nonneg_right T2a (by linarith : 0 ≤ R + 2 * S)
      nlinarith only [this, g1]
    have g3 : 27 * (R * S) ≤ 4 * (R + 2 * S) ^ 2 := by
      nlinarith [sq_nonneg (8 * R - 11 * S), pow_pos S0 2]
    have g4 := pow_le_pow_left₀ (mul_nonneg (add_nonneg T10 T20) (by linarith : (0:ℝ) ≤ R + 2 * S)) g2 2
    have g5 := mul_le_mul_of_nonneg_left g3 (sq_nonneg (T1 + T2))
    nlinarith only [g4, g5]

set_option maxHeartbeats 800000 in

theorem paired_le {p q a b aa bb : C3} {R S D : ℝ} (h : RealPair p q R S D) (R0 : 0 < R) (S0 : 0 < S)
    (ha : ⟪p, a⟫ = 0) (hb : ⟪q, b⟫ = 0) (haa : ⟪p, aa⟫ = 0) (hbb : ⟪q, bb⟫ = 0) (naa : ‖aa‖ = ‖a‖)
    (nbb : ‖bb‖ = ‖b‖) (flip : Tp p (-q) a bb = Tp q (-p) b aa) :
    (Tp p q a b + Tp p (-q) a bb) * Real.sqrt (R * S) ≤ 4 / (3 * Real.sqrt 3) * (R + S) * (‖a‖ * ‖b‖) := by
  set n := ‖a‖ * ‖b‖ with hn
  have n0 : 0 ≤ n := by positivity
  have sq : (Tp p q a b + Tp p (-q) a bb) ^ 2 * (R * S) ≤ 4 / 27 * (2 * (R + S) * n) ^ 2 := by
    have core : ∀ (p q a b bb : C3) (R S D : ℝ), RealPair p q R S D → 0 < S → S ≤ R → ⟪p, a⟫ = 0 → ⟪q, b⟫ = 0 →
        ⟪q, bb⟫ = 0 → ‖bb‖ = ‖b‖ →
        (Tp p q a b + Tp p (-q) a bb) ^ 2 * (R * S) ≤ 4 / 27 * (2 * (R + S) * (‖a‖ * ‖b‖)) ^ 2 := by
      intro p q a b bb R S D g S0 RS ha hb hbb nbb
      by_cases D0 : 0 ≤ D
      · exact paired_core g S0 RS D0 ha hb hbb nbb rfl
      have g' : RealPair p (-q) R S (-D) := by
        refine ⟨g.pp, ?_, ?_, ?_⟩
        · rw [inner_neg_left, inner_neg_right, neg_neg, g.qq]
        · rw [inner_neg_right, g.pq]; push_cast; ring
        · rw [inner_neg_left, g.qp]; push_cast; ring
      have z := paired_core (a := a) (b := bb) (bb := b) g' S0 RS (by linarith) ha
        (by rw [inner_neg_left, hbb, neg_zero]) (by rw [inner_neg_left, hb, neg_zero]) nbb.symm rfl
      rw [neg_neg, add_comm, nbb] at z
      exact z
    by_cases RS : S ≤ R
    · exact core p q a b bb R S D h S0 RS ha hb hbb nbb
    have h' : RealPair q p S R D := ⟨h.qq, h.pp, h.qp, h.pq⟩
    have z := core q p b a aa S R D h' R0 (le_of_lt (not_le.1 RS)) hb ha haa naa
    rw [Tp_comm q p b a, ← flip] at z
    have e : 4 / 27 * (2 * (S + R) * (‖b‖ * ‖a‖)) ^ 2 = 4 / 27 * (2 * (R + S) * n) ^ 2 := by rw [hn]; ring
    have e' : S * R = R * S := mul_comm _ _
    rw [e, e'] at z
    exact z
  have s3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have l0 : 0 ≤ (Tp p q a b + Tp p (-q) a bb) * Real.sqrt (R * S) :=
    mul_nonneg (add_nonneg (Tp_nn _ _ _ _) (Tp_nn _ _ _ _)) (Real.sqrt_nonneg _)
  refine (pow_le_pow_iff_left₀ l0 (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg R0.le S0.le)]
  refine sq.trans (le_of_eq ?_)
  have e3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [e3]; ring

#print axioms sym_le
#print axioms frame_le
#print axioms leg_le
#print axioms paired_le

end Jacobs.Geometry.Pair
