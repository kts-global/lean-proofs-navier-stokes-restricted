import E37P67_Shell_v1
import E37P68_Weights_v1

set_option autoImplicit false
set_option linter.all false

open Set MeasureTheory Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Dissipation Jacobs.Geometry.Climb
open Jacobs.Geometry.HighSelf (em rho be dotm)
open Jacobs.Geometry.Pair (C3 pr pairv Tp)
open Jacobs.Geometry.Cyclic Jacobs.Geometry.Disturbed Jacobs.Geometry.Reference
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Sharp

local notation "⟪" x ", " y "⟫" => inner ℂ x y

def cc (a : Fin 3) : ℤ := if a = 2 then 3 else 7

section ring
variable {R : Type*} [CommRing R]

def Nf (q z : Fin 3 → R) (i : Fin 3) (s K : R) : R :=
  K * (q (i+1) ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) + z i ^ 2 + 2 * s * q (i+1) * z (i+1) * z i)
    - 4 * q (i+1) ^ 2 * z i ^ 2

def Psi (q z : Fin 3 → R) (n0 : R) (co co' K K' : Fin 3 → R) : R :=
  n0 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)
    - ((∑ i, co i * Nf q z i 1 (K i)) + ∑ i, co' i * Nf q z i (-1) (K' i))

lemma Psi_combo (q f g : Fin 3 → R) (n0 : R) (co co' K K' : Fin 3 → R) (α β : R) :
    Psi q (fun t => α * f t + β * g t) n0 co co' K K'
      = α ^ 2 * Psi q f n0 co co' K K'
        + α * β * (Psi q (fun t => f t + g t) n0 co co' K K' - Psi q f n0 co co' K K' - Psi q g n0 co co' K K')
        + β ^ 2 * Psi q g n0 co co' K K' := by
  simp only [Psi, Nf, Fin.sum_univ_three, show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl]
  ring

end ring

lemma Psi_cast (q z : Fin 3 → ℤ) (n0 : ℤ) (co co' K K' : Fin 3 → ℤ) :
    ((Psi q z n0 co co' K K' : ℤ) : ℝ)
      = Psi (fun t => (q t : ℝ)) (fun t => (z t : ℝ)) (n0 : ℝ) (fun t => (co t : ℝ)) (fun t => (co' t : ℝ))
          (fun t => (K t : ℝ)) (fun t => (K' t : ℝ)) := by
  simp only [Psi, Nf, Fin.sum_univ_three]
  push_cast
  ring

def KI (q : Fin 3 → ℤ) (s : ℤ) (i : Fin 3) : ℤ := q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + 1 + 2 * s * q i
def FF (K w : ℤ) : ℤ := if K = 0 then 1 else K ^ 2 * w
def LL6 (q w w' : Fin 3 → ℤ) : ℤ :=
  FF (KI q 1 0) (w 0) * FF (KI q 1 1) (w 1) * FF (KI q 1 2) (w 2)
    * (FF (KI q (-1) 0) (w' 0) * FF (KI q (-1) 1) (w' 1) * FF (KI q (-1) 2) (w' 2))
def WW (w w' : Fin 3 → ℤ) : ℤ := w 0 + w 1 + w 2 + (w' 0 + w' 1 + w' 2)

def coef (q w w' : Fin 3 → ℤ) (s : ℤ) (v : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  if KI q s i = 0 then 0 else 2500 * WW w w' * cc (i+1) ^ 2 * (LL6 q w w' / FF (KI q s i) (v i))
def psiZ (q w w' z : Fin 3 → ℤ) : ℤ :=
  Psi q z (4 * LL6 q w w' * 531 ^ 2) (coef q w w' 1 w) (coef q w w' (-1) w') (KI q 1) (KI q (-1))

def jm (q : Fin 3 → ℤ) : Fin 3 := if q 0 < q 1 then (if q 1 < q 2 then 2 else 1) else (if q 0 < q 2 then 2 else 0)
def fv (q : Fin 3 → ℤ) : Fin 3 → ℤ := fun t => if t = jm q + 1 then q (jm q) else if t = jm q then -q (jm q + 1) else 0
def gv (q : Fin 3 → ℤ) : Fin 3 → ℤ := fun t => if t = jm q + 2 then q (jm q) else if t = jm q then -q (jm q + 2) else 0

def Good (q w w' : Fin 3 → ℤ) : Prop :=
  0 < q (jm q) ∧ (∀ i, 0 ≤ w i ∧ 0 ≤ w' i) ∧ (∀ i, KI q 1 i ≠ 0 → 0 < w i) ∧ (∀ i, KI q (-1) i ≠ 0 → 0 < w' i)
    ∧ 0 ≤ psiZ q w w' (fv q) ∧ 0 ≤ psiZ q w w' (gv q)
    ∧ (psiZ q w w' (fun t => fv q t + gv q t) - psiZ q w w' (fv q) - psiZ q w w' (gv q)) ^ 2
        ≤ 4 * psiZ q w w' (fv q) * psiZ q w w' (gv q)

instance (q w w' : Fin 3 → ℤ) : Decidable (Good q w w') := by unfold Good; infer_instance

def look (a b c : ℕ) : List ℕ := ((wt.getD a []).getD b []).getD c []
def wp (a b c : ℕ) : Fin 3 → ℤ := fun i => ((look a b c).getD (2 * i.val) 0 : ℤ)
def wm (a b c : ℕ) : Fin 3 → ℤ := fun i => ((look a b c).getD (2 * i.val + 1) 0 : ℤ)

def okAt (a b c : ℕ) : Bool :=
  if 0 < a ^ 2 + b ^ 2 + c ^ 2 ∧ a ^ 2 + b ^ 2 + c ^ 2 < 77
  then decide (Good ![(a:ℤ), (b:ℤ), (c:ℤ)] (wp a b c) (wm a b c)) else true

def okPlane (a : ℕ) : Bool := (List.range 9).all fun b => (List.range 9).all fun c => okAt a b c

theorem plane0 : okPlane 0 = true := by decide +kernel
theorem plane1 : okPlane 1 = true := by decide +kernel
theorem plane2 : okPlane 2 = true := by decide +kernel
theorem plane3 : okPlane 3 = true := by decide +kernel
theorem plane4 : okPlane 4 = true := by decide +kernel
theorem plane5 : okPlane 5 = true := by decide +kernel
theorem plane6 : okPlane 6 = true := by decide +kernel
theorem plane7 : okPlane 7 = true := by decide +kernel
theorem plane8 : okPlane 8 = true := by decide +kernel

lemma ok_all {a b c : ℕ} (ha : a < 9) (hb : b < 9) (hc : c < 9) : okAt a b c = true := by
  have h : okPlane a = true := by
    interval_cases a
    · exact plane0
    · exact plane1
    · exact plane2
    · exact plane3
    · exact plane4
    · exact plane5
    · exact plane6
    · exact plane7
    · exact plane8
  unfold okPlane at h
  rw [List.all_eq_true] at h
  have h1 := h b (List.mem_range.2 hb)
  rw [List.all_eq_true] at h1
  exact h1 c (List.mem_range.2 hc)

lemma binary_nn {α β A B C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (h : B ^ 2 ≤ 4 * A * C) :
    0 ≤ α ^ 2 * A + α * β * B + β ^ 2 * C := by
  rcases hA.lt_or_eq with A0 | A0
  · have e : 4 * A * (α ^ 2 * A + α * β * B + β ^ 2 * C) = (2 * A * α + B * β) ^ 2 + (4 * A * C - B ^ 2) * β ^ 2 := by
      ring
    have p : 0 ≤ 4 * A * (α ^ 2 * A + α * β * B + β ^ 2 * C) := by
      rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right p (by linarith)
  · have B0 : B = 0 := by
      rw [← A0, mul_zero, zero_mul] at h
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _))
    rw [B0, ← A0]
    have := mul_nonneg (sq_nonneg β) hC
    linarith

def qz (q : Fin 3 → ℤ) (z : Fin 3 → ℝ) : ℝ := (q 0 : ℝ) * z 0 + (q 1 : ℝ) * z 1 + (q 2 : ℝ) * z 2

lemma psi_nonneg {q w w' : Fin 3 → ℤ} (G : Good q w w') {z : Fin 3 → ℝ} (hz : qz q z = 0) :
    0 ≤ Psi (fun t => (q t : ℝ)) z ((4 * LL6 q w w' * 531 ^ 2 : ℤ) : ℝ) (fun t => (coef q w w' 1 w t : ℝ))
      (fun t => (coef q w w' (-1) w' t : ℝ)) (fun t => (KI q 1 t : ℝ)) (fun t => (KI q (-1) t : ℝ)) := by
  obtain ⟨j0, -, -, -, hA, hC, hB⟩ := G
  have jr : (q (jm q) : ℝ) ≠ 0 := by exact_mod_cast j0.ne'
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = z (jm q + 1) / (q (jm q) : ℝ) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = z (jm q + 2) / (q (jm q) : ℝ) := ⟨_, rfl⟩
  have split : z = fun t => α * (fv q t : ℝ) + β * (gv q t : ℝ) := by
    funext t
    unfold qz at hz
    subst hα hβ
    unfold fv gv
    have key : ∀ j : Fin 3, jm q = j → z t = z (j + 1) / (q j : ℝ) * ((if t = j + 1 then q j else if t = j then -q (j + 1) else 0 : ℤ) : ℝ)
        + z (j + 2) / (q j : ℝ) * ((if t = j + 2 then q j else if t = j then -q (j + 2) else 0 : ℤ) : ℝ) := by
      intro j hj
      rw [hj] at jr
      fin_cases j <;> fin_cases t <;> simp [show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl,
        show (2:Fin 3) + 1 = 0 from rfl, show (0:Fin 3) + 2 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
        show (2:Fin 3) + 2 = 1 from rfl] at jr ⊢ <;> field_simp <;> linarith
    exact key (jm q) rfl
  have c : ∀ v : Fin 3 → ℤ, Psi (fun t => (q t : ℝ)) (fun t => (v t : ℝ)) ((4 * LL6 q w w' * 531 ^ 2 : ℤ) : ℝ)
      (fun t => (coef q w w' 1 w t : ℝ)) (fun t => (coef q w w' (-1) w' t : ℝ)) (fun t => (KI q 1 t : ℝ))
      (fun t => (KI q (-1) t : ℝ)) = ((psiZ q w w' v : ℤ) : ℝ) := fun v => (Psi_cast _ _ _ _ _ _ _).symm
  have s : (fun t => (fv q t : ℝ) + (gv q t : ℝ)) = fun t => (((fun u => fv q u + gv q u) t : ℤ) : ℝ) := by
    funext t; push_cast; rfl
  rw [split, Psi_combo, s, c, c, c]
  refine binary_nn (by exact_mod_cast hA) (by exact_mod_cast hC) ?_
  exact_mod_cast hB

def nq (q : Fin 3 → ℤ) : ℝ := (q 0 : ℝ) ^ 2 + (q 1 : ℝ) ^ 2 + (q 2 : ℝ) ^ 2
def KR (q : Fin 3 → ℤ) (i : Fin 3) (s : ℝ) : ℝ := nq q + 1 + 2 * s * (q i : ℝ)
def sq3 (z : Fin 3 → ℝ) : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2
def Qf (q : Fin 3 → ℤ) (z : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  Nf (fun t => (q t : ℝ)) z i s (KR q i s) / KR q i s

def term (q : Fin 3 → ℤ) (x y : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : ℝ :=
  (cc (i+1) : ℝ) / 2 * Real.sqrt (Qf q x i s + Qf q y i s) / Real.sqrt (KR q i s)
def Sum6 (q : Fin 3 → ℤ) (x y : Fin 3 → ℝ) : ℝ := ∑ i, (term q x y i 1 + term q x y i (-1))

lemma sq3_nn (z : Fin 3 → ℝ) : 0 ≤ sq3 z := by unfold sq3; positivity

lemma cc_nn (a : Fin 3) : (0:ℝ) ≤ (cc a : ℝ) := by unfold cc; split_ifs <;> norm_num

lemma KR_eq (q : Fin 3 → ℤ) (i : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    KR q i s = ∑ t, ((q t : ℝ) + if t = i then s else 0) ^ 2 := by
  unfold KR nq
  rcases hs with rfl | rfl <;> fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

lemma KR_nn (q : Fin 3 → ℤ) (i : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) : 0 ≤ KR q i s := by
  rw [KR_eq q i s hs]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma Nf_nn {q : Fin 3 → ℤ} {z : Fin 3 → ℝ} (hz : qz q z = 0) (i : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    0 ≤ Nf (fun t => (q t : ℝ)) z i s (KR q i s) := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun t : Fin 3 => (q t : ℝ) + if t = i then s else 0)
    (fun t : Fin 3 => (q (i+1) : ℝ) * z t + if t = i + 1 then s * z i else 0)
  rw [← KR_eq q i s hs] at cs
  unfold qz at hz
  have dot : ∑ t : Fin 3, ((q t : ℝ) + if t = i then s else 0) * ((q (i+1) : ℝ) * z t + if t = i + 1 then s * z i else 0)
      = 2 * s * (q (i+1) : ℝ) * z i := by
    fin_cases i
    · simp [Fin.sum_univ_three, show (0:Fin 3) + 1 = 1 from rfl]
      linear_combination (q 1 : ℝ) * hz
    · simp [Fin.sum_univ_three, show (1:Fin 3) + 1 = 2 from rfl]
      linear_combination (q 2 : ℝ) * hz
    · simp [Fin.sum_univ_three, show (2:Fin 3) + 1 = 0 from rfl]
      linear_combination (q 0 : ℝ) * hz
  have len : ∑ t : Fin 3, ((q (i+1) : ℝ) * z t + if t = i + 1 then s * z i else 0) ^ 2
      = (q (i+1) : ℝ) ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) + z i ^ 2 + 2 * s * (q (i+1) : ℝ) * z (i+1) * z i := by
    rcases hs with rfl | rfl <;> fin_cases i <;> simp [Fin.sum_univ_three, show (0:Fin 3) + 1 = 1 from rfl,
      show (1:Fin 3) + 1 = 2 from rfl, show (2:Fin 3) + 1 = 0 from rfl] <;> ring
  rw [dot, len] at cs
  have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have e : (2 * s * (q (i+1) : ℝ) * z i) ^ 2 = 4 * (q (i+1) : ℝ) ^ 2 * z i ^ 2 := by
    linear_combination (4 * (q (i+1) : ℝ) ^ 2 * z i ^ 2) * s2
  rw [e] at cs
  unfold Nf
  linarith

lemma Qf_nn {q : Fin 3 → ℤ} {z : Fin 3 → ℝ} (hz : qz q z = 0) (i : Fin 3) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    0 ≤ Qf q z i s := div_nonneg (Nf_nn hz i s hs) (KR_nn q i s hs)

lemma term_nn (q : Fin 3 → ℤ) (x y : Fin 3 → ℝ) (i : Fin 3) (s : ℝ) : 0 ≤ term q x y i s :=
  div_nonneg (mul_nonneg (div_nonneg (cc_nn _) zero_le_two) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma finite_part {q w w' : Fin 3 → ℤ} (G : Good q w w') {x y : Fin 3 → ℝ} (hx : qz q x = 0) (hy : qz q y = 0) :
    Sum6 q x y ≤ 531 / 50 * Real.sqrt (sq3 x + sq3 y) := by
  have px := psi_nonneg G hx
  have py := psi_nonneg G hy
  obtain ⟨j0, wnn, wp1, wm1, -⟩ := G
  obtain ⟨s, hs⟩ : ∃ s : Bool → ℝ, s = fun b => cond b 1 (-1) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 × Bool → ℤ, v = fun p => cond p.2 (w p.1) (w' p.1) := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : Fin 3 × Bool → ℤ, K = fun p => KI q (cond p.2 1 (-1)) p.1 := ⟨_, rfl⟩
  have spm : ∀ b, s b = 1 ∨ s b = -1 := fun b => by rw [hs]; cases b <;> simp
  have KK : ∀ p : Fin 3 × Bool, KR q p.1 (s p.2) = (K p : ℝ) := by
    rintro ⟨i, b⟩
    cases b <;> simp [hs, hK, KR, KI, nq] <;> ring
  have vnn : ∀ p, (0:ℝ) ≤ (v p : ℝ) := fun p => by
    rw [hv]; obtain ⟨i, b⟩ := p; cases b
    · exact_mod_cast (wnn i).2
    · exact_mod_cast (wnn i).1
  have vpos : ∀ p, K p ≠ 0 → (0:ℝ) < (v p : ℝ) := by
    intro p h
    rw [hK] at h; rw [hv]; obtain ⟨i, b⟩ := p; cases b
    · exact_mod_cast wm1 i h
    · exact_mod_cast wp1 i h
  obtain ⟨t, ht⟩ : ∃ t : Fin 3 × Bool → ℝ, t = fun p => term q x y p.1 (s p.2) := ⟨_, rfl⟩
  have e6 : Sum6 q x y = ∑ p, t p := by
    unfold Sum6
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool, ht, hs]
    rfl
  have zero : ∀ p, K p = 0 → t p = 0 := fun p h => by
    rw [ht]; show term q x y p.1 (s p.2) = 0
    unfold term
    rw [KK p, h, Int.cast_zero, Real.sqrt_zero, div_zero]
  have CS := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun p => Real.sqrt (v p : ℝ))
    (fun p => t p / Real.sqrt (v p : ℝ))
  have l : ∑ p, Real.sqrt (v p : ℝ) * (t p / Real.sqrt (v p : ℝ)) = ∑ p, t p := by
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : K p = 0
    · rw [zero p h]; simp
    · rw [mul_div_cancel₀]
      exact (Real.sqrt_pos.2 (vpos p h)).ne'
  have f2 : ∑ p, Real.sqrt (v p : ℝ) ^ 2 = ((WW w w' : ℤ) : ℝ) := by
    simp only [Real.sq_sqrt (vnn _)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hv, cond_true, cond_false, Fin.sum_univ_three]
    unfold WW; push_cast; ring

  have W0 : (0:ℝ) < ((WW w w' : ℤ) : ℝ) := by
    have h0 : KI q 1 (jm q) ≠ 0 := by
      unfold KI
      have h1 := sq_nonneg (q 0)
      have h2 := sq_nonneg (q 1)
      have h3 := sq_nonneg (q 2)
      omega
    have p1 := vpos (jm q, true) (by rw [hK]; exact h0)
    rw [← f2]
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨(jm q, true), Finset.mem_univ _, ?_⟩
    rw [Real.sq_sqrt (vnn _)]; exact p1
  have F0 : ∀ p : Fin 3 × Bool, FF (K p) (v p) ≠ 0 := by
    intro p
    unfold FF
    split_ifs with h
    · exact one_ne_zero
    · have := vpos p h
      have v0 : v p ≠ 0 := by
        intro c; rw [c, Int.cast_zero] at this; exact lt_irrefl _ this
      exact mul_ne_zero (pow_ne_zero 2 h) v0
  have LF : LL6 q w w' = ∏ p, FF (K p) (v p) := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_bool, hK, hv, cond_true, cond_false, Fin.prod_univ_three]
    unfold LL6; ring
  have L0 : (0:ℤ) < LL6 q w w' := by
    rw [LF]
    refine Finset.prod_pos fun p _ => ?_
    unfold FF
    split_ifs with h
    · exact one_pos
    · have := vpos p h
      exact mul_pos (by positivity) (by exact_mod_cast this)
  obtain ⟨g, hg⟩ : ∃ g : Fin 3 × Bool → ℝ, g = fun p =>
      (cc (p.1+1) : ℝ) ^ 2 * (Nf (fun t => (q t : ℝ)) x p.1 (s p.2) (KR q p.1 (s p.2))
        + Nf (fun t => (q t : ℝ)) y p.1 (s p.2) (KR q p.1 (s p.2))) / (4 * (K p : ℝ) ^ 2 * (v p : ℝ)) := ⟨_, rfl⟩
  have g2 : ∀ p, (t p / Real.sqrt (v p : ℝ)) ^ 2 = g p := by
    intro p
    by_cases h : K p = 0
    · rw [zero p h, hg]; simp [h]
    have Kp : (0:ℝ) < (K p : ℝ) := by
      rw [← KK p]
      refine lt_of_le_of_ne (KR_nn q _ _ (spm _)) ?_
      rw [KK p]; exact_mod_cast (Ne.symm h)
    have vp := vpos p h
    have Qx := Qf_nn hx p.1 (s p.2) (spm _)
    have Qy := Qf_nn hy p.1 (s p.2) (spm _)
    rw [div_pow, Real.sq_sqrt (vnn p), ht, hg]
    show (term q x y p.1 (s p.2)) ^ 2 / (v p : ℝ) = _
    unfold term
    rw [div_pow, mul_pow, Real.sq_sqrt (add_nonneg Qx Qy), Real.sq_sqrt (KR_nn q _ _ (spm _))]
    unfold Qf
    rw [KK p]
    have k0 := Kp.ne'
    have v0 := vp.ne'
    field_simp
    simp only [KK p]
    ring
  have coefR : ∀ p : Fin 3 × Bool, (coef q w w' (cond p.2 1 (-1)) (cond p.2 w w') p.1 : ℝ)
      = 2500 * ((WW w w' : ℤ) : ℝ) * ((LL6 q w w' : ℤ) : ℝ) * ((cc (p.1+1) : ℝ) ^ 2
          * (if K p = 0 then 0 else 1 / ((K p : ℝ) ^ 2 * (v p : ℝ)))) := by
    intro p
    have eK : KI q (cond p.2 1 (-1)) p.1 = K p := by rw [hK]
    have ev : (cond p.2 w w') p.1 = v p := by
      rw [hv]; show _ = cond p.2 (w p.1) (w' p.1); cases p.2 <;> rfl
    unfold coef
    rw [eK, ev]
    by_cases h : K p = 0
    · rw [if_pos h, if_pos h]; simp
    rw [if_neg h, if_neg h]
    have dvd : FF (K p) (v p) ∣ LL6 q w w' := by
      rw [LF]; exact Finset.dvd_prod_of_mem (fun p => FF (K p) (v p)) (Finset.mem_univ p)
    have F : FF (K p) (v p) = K p ^ 2 * v p := by unfold FF; rw [if_neg h]
    have k0 : (K p : ℝ) ≠ 0 := by exact_mod_cast h
    have v0 : (v p : ℝ) ≠ 0 := (vpos p h).ne'
    have FR : ((FF (K p) (v p) : ℤ) : ℝ) = (K p : ℝ) ^ 2 * (v p : ℝ) := by rw [F]; push_cast; ring
    have q' : ((LL6 q w w' / FF (K p) (v p) : ℤ) : ℝ) = ((LL6 q w w' : ℤ) : ℝ) / ((K p : ℝ) ^ 2 * (v p : ℝ)) := by
      rw [Int.cast_div dvd (by rw [FR]; exact mul_ne_zero (pow_ne_zero 2 k0) v0), FR]
    rw [Int.cast_mul, Int.cast_mul, Int.cast_mul, q']
    push_cast
    ring
  have bound : ∀ z : Fin 3 → ℝ,
      0 ≤ Psi (fun t => (q t : ℝ)) z ((4 * LL6 q w w' * 531 ^ 2 : ℤ) : ℝ) (fun t => (coef q w w' 1 w t : ℝ))
        (fun t => (coef q w w' (-1) w' t : ℝ)) (fun t => (KI q 1 t : ℝ)) (fun t => (KI q (-1) t : ℝ)) →
      ∑ p : Fin 3 × Bool, (cc (p.1+1) : ℝ) ^ 2 * Nf (fun t => (q t : ℝ)) z p.1 (s p.2) (KR q p.1 (s p.2))
          / (4 * (K p : ℝ) ^ 2 * (v p : ℝ)) ≤ (531 / 50) ^ 2 * sq3 z / ((WW w w' : ℤ) : ℝ) := by
    intro z h
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ p : Fin 3 × Bool, (cc (p.1+1) : ℝ) ^ 2
        * Nf (fun t => (q t : ℝ)) z p.1 (s p.2) (KR q p.1 (s p.2)) / (4 * (K p : ℝ) ^ 2 * (v p : ℝ)) := ⟨_, rfl⟩
    rw [← hS]
    have e : (∑ i, (coef q w w' 1 w i : ℝ) * Nf (fun t => (q t : ℝ)) z i 1 (KI q 1 i : ℝ))
        + ∑ i, (coef q w w' (-1) w' i : ℝ) * Nf (fun t => (q t : ℝ)) z i (-1) (KI q (-1) i : ℝ)
        = 2500 * ((WW w w' : ℤ) : ℝ) * ((LL6 q w w' : ℤ) : ℝ) * (4 * S) := by
      have one : (∑ i, (coef q w w' 1 w i : ℝ) * Nf (fun t => (q t : ℝ)) z i 1 (KI q 1 i : ℝ))
          + ∑ i, (coef q w w' (-1) w' i : ℝ) * Nf (fun t => (q t : ℝ)) z i (-1) (KI q (-1) i : ℝ)
          = ∑ p : Fin 3 × Bool, (coef q w w' (cond p.2 1 (-1)) (cond p.2 w w') p.1 : ℝ)
              * Nf (fun t => (q t : ℝ)) z p.1 (s p.2) (KR q p.1 (s p.2)) := by
        rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fintype.sum_bool, KK (i, true), KK (i, false), hK, hs]
        rfl
      rw [one, hS, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coefR p]
      by_cases h : K p = 0
      · simp [h]
      rw [if_neg h]
      have k0 : (K p : ℝ) ≠ 0 := by exact_mod_cast h
      have v0 : (v p : ℝ) ≠ 0 := (vpos p h).ne'
      field_simp
    unfold Psi at h
    rw [e] at h
    have LR : (0:ℝ) < ((LL6 q w w' : ℤ) : ℝ) := by exact_mod_cast L0
    have n0 : ((4 * LL6 q w w' * 531 ^ 2 : ℤ) : ℝ) = 4 * ((LL6 q w w' : ℤ) : ℝ) * 531 ^ 2 := by push_cast; ring
    rw [n0] at h
    have h' : 0 ≤ ((LL6 q w w' : ℤ) : ℝ) * (4 * (531 ^ 2 * sq3 z - 2500 * ((WW w w' : ℤ) : ℝ) * S)) := by
      unfold sq3; nlinarith [h]
    have h2 := nonneg_of_mul_nonneg_right h' LR
    rw [le_div_iff₀ W0]
    linarith
  have gs : ∑ p, g p ≤ (531 / 50) ^ 2 * (sq3 x + sq3 y) / ((WW w w' : ℤ) : ℝ) := by
    have bx := bound x px
    have by' := bound y py
    have e : ∑ p, g p
        = (∑ p : Fin 3 × Bool, (cc (p.1+1) : ℝ) ^ 2 * Nf (fun t => (q t : ℝ)) x p.1 (s p.2) (KR q p.1 (s p.2))
            / (4 * (K p : ℝ) ^ 2 * (v p : ℝ)))
          + ∑ p : Fin 3 × Bool, (cc (p.1+1) : ℝ) ^ 2 * Nf (fun t => (q t : ℝ)) y p.1 (s p.2) (KR q p.1 (s p.2))
            / (4 * (K p : ℝ) ^ 2 * (v p : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hg, ← add_div, ← mul_add]
    rw [e, mul_add, add_div]
    exact add_le_add bx by'
  rw [e6, ← l]
  refine CS.trans ?_
  rw [f2]
  simp only [g2]
  have r0 : 0 ≤ sq3 x + sq3 y := add_nonneg (sq3_nn _) (sq3_nn _)
  refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt gs) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
  rw [← Real.sqrt_mul W0.le, mul_div_cancel₀ _ W0.ne', Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]

lemma weights_cs (d : Fin 3 → ℝ) (d0 : ∀ i, 0 ≤ d i) :
    ∑ i : Fin 3, (cc (i+1) : ℝ) * Real.sqrt (d i) ≤ Real.sqrt 107 * Real.sqrt (∑ i, d i) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin 3 => (cc (i+1) : ℝ)) (fun i => Real.sqrt (d i))
  have a : ∑ i : Fin 3, (cc (i+1) : ℝ) ^ 2 = 107 := by
    rw [Fin.sum_univ_three]
    simp [cc, show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl, show (2:Fin 3) + 1 = 0 from rfl]
    norm_num
  have b : ∑ i : Fin 3, Real.sqrt (d i) ^ 2 = ∑ i, d i := Finset.sum_congr rfl fun i _ => Real.sq_sqrt (d0 i)
  rwa [a, b] at h

lemma two_cs {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Real.sqrt a * Real.sqrt c + Real.sqrt b * Real.sqrt d ≤ Real.sqrt (a + b) * Real.sqrt (c + d) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ ![Real.sqrt a, Real.sqrt b] ![Real.sqrt c, Real.sqrt d]
  simpa [Fin.sum_univ_two, Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt hc, Real.sq_sqrt hd] using h

lemma high_part (q : Fin 3 → ℤ) (hq : (77:ℝ) ≤ nq q) (x y : Fin 3 → ℝ) :
    Sum6 q x y ≤ 531 / 50 * Real.sqrt (sq3 x + sq3 y) := by
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = nq q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = sq3 x + sq3 y := ⟨_, rfl⟩
  rw [← hr]
  rw [← hn] at hq
  have r0 : 0 ≤ r := by rw [hr]; exact add_nonneg (sq3_nn _) (sq3_nn _)
  obtain ⟨D, hD⟩ : ∃ D : Fin 3 → ℝ, D = fun i => (q (i+1) : ℝ) ^ 2 * r + (x i ^ 2 + y i ^ 2) := ⟨_, rfl⟩
  have D0 : ∀ i, 0 ≤ D i := fun i => by
    rw [hD]; exact add_nonneg (mul_nonneg (sq_nonneg _) r0) (by positivity)
  have pair : ∀ i : Fin 3, term q x y i 1 + term q x y i (-1)
      ≤ (cc (i+1) : ℝ) * Real.sqrt (D i) * Real.sqrt (n + 1) / (n - 1) := by
    intro i
    have qi : (q i : ℝ) ^ 2 ≤ n := by
      rw [hn]; unfold nq
      have h1 := sq_nonneg (q 0 : ℝ)
      have h2 := sq_nonneg (q 1 : ℝ)
      have h3 := sq_nonneg (q 2 : ℝ)
      fin_cases i <;> simp <;> linarith
    have Ke : ∀ s : ℝ, KR q i s = n + 1 + 2 * s * (q i : ℝ) := fun s => by rw [hn]; rfl
    have two : 2 * |(q i : ℝ)| ≤ n := by
      have h1 : (2 * |(q i : ℝ)|) ^ 2 ≤ n ^ 2 := by
        rw [mul_pow, sq_abs]
        nlinarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 h1
    have a1 := le_abs_self (q i : ℝ)
    have a2 := neg_abs_le (q i : ℝ)
    have Kp : 0 < KR q i 1 := by rw [Ke]; linarith
    have Km : 0 < KR q i (-1) := by rw [Ke]; linarith
    obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun s =>
        ((q (i+1) : ℝ) ^ 2 * sq3 x + x i ^ 2 + 2 * s * (q (i+1) : ℝ) * x (i+1) * x i)
          + ((q (i+1) : ℝ) ^ 2 * sq3 y + y i ^ 2 + 2 * s * (q (i+1) : ℝ) * y (i+1) * y i) := ⟨_, rfl⟩
    have Msum : M 1 + M (-1) = 2 * D i := by rw [hM, hD, hr]; ring
    have Mnn : ∀ s : ℝ, s = 1 ∨ s = -1 → 0 ≤ M s := by
      intro s hs
      have one : ∀ z : Fin 3 → ℝ, 0 ≤ (q (i+1) : ℝ) ^ 2 * sq3 z + z i ^ 2 + 2 * s * (q (i+1) : ℝ) * z (i+1) * z i := by
        intro z
        have e : (q (i+1) : ℝ) ^ 2 * sq3 z + z i ^ 2 + 2 * s * (q (i+1) : ℝ) * z (i+1) * z i
            = ∑ t : Fin 3, ((q (i+1) : ℝ) * z t + if t = i + 1 then s * z i else 0) ^ 2 := by
          unfold sq3
          rcases hs with rfl | rfl <;> fin_cases i <;> simp [Fin.sum_univ_three, show (0:Fin 3) + 1 = 1 from rfl,
            show (1:Fin 3) + 1 = 2 from rfl, show (2:Fin 3) + 1 = 0 from rfl] <;> ring
        rw [e]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [hM]; exact add_nonneg (one x) (one y)
    have le : ∀ s : ℝ, 0 < KR q i s → Qf q x i s + Qf q y i s ≤ M s := by
      intro s K0
      have one : ∀ z : Fin 3 → ℝ, Qf q z i s
          ≤ (q (i+1) : ℝ) ^ 2 * sq3 z + z i ^ 2 + 2 * s * (q (i+1) : ℝ) * z (i+1) * z i := by
        intro z
        unfold Qf Nf sq3
        rw [div_le_iff₀ K0]
        have := mul_nonneg (sq_nonneg (q (i+1) : ℝ)) (sq_nonneg (z i))
        nlinarith
      rw [hM]; exact add_le_add (one x) (one y)
    have t : ∀ s : ℝ, 0 < KR q i s → term q x y i s
        ≤ (cc (i+1) : ℝ) / 2 * (Real.sqrt (M s) * Real.sqrt (1 / KR q i s)) := by
      intro s K0
      unfold term
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (cc_nn _) zero_le_two)
      exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (le s K0)) (Real.sqrt_nonneg _)
    have kk : 1 / KR q i 1 + 1 / KR q i (-1) ≤ 2 * (n + 1) / (n - 1) ^ 2 := by
      have n1 : 0 < n - 1 := by linarith
      have e : 1 / KR q i 1 + 1 / KR q i (-1) = 2 * (n + 1) / (KR q i 1 * KR q i (-1)) := by
        rw [div_add_div _ _ Kp.ne' Km.ne', Ke, Ke]; congr 1; ring
      have prod : (n - 1) ^ 2 ≤ KR q i 1 * KR q i (-1) := by
        rw [Ke, Ke]; nlinarith
      rw [e]
      exact div_le_div_of_nonneg_left (by linarith) (pow_pos n1 2) prod
    have sum := add_le_add (t 1 Kp) (t (-1) Km)
    rw [← mul_add] at sum
    refine sum.trans ?_
    have cs := two_cs (Mnn 1 (Or.inl rfl)) (Mnn (-1) (Or.inr rfl)) (one_div_nonneg.2 Kp.le) (one_div_nonneg.2 Km.le)
    refine (mul_le_mul_of_nonneg_left cs (div_nonneg (cc_nn _) zero_le_two)).trans ?_
    rw [Msum]
    have n1 : 0 < n - 1 := by linarith
    have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt kk) (Real.sqrt_nonneg (2 * D i))
    refine (mul_le_mul_of_nonneg_left h (div_nonneg (cc_nn _) zero_le_two)).trans (le_of_eq ?_)
    have e : Real.sqrt (2 * D i) * Real.sqrt (2 * (n + 1) / (n - 1) ^ 2)
        = 2 * (Real.sqrt (D i) * Real.sqrt (n + 1)) / (n - 1) := by
      have s2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      rw [Real.sqrt_mul zero_le_two, Real.sqrt_div (by linarith), Real.sqrt_mul zero_le_two, Real.sqrt_sq n1.le]
      rw [mul_div_assoc', show Real.sqrt 2 * Real.sqrt (D i) * (Real.sqrt 2 * Real.sqrt (n + 1))
        = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt (D i) * Real.sqrt (n + 1)) by ring, s2]
    rw [e]; ring
  have S : Sum6 q x y ≤ ∑ i : Fin 3, (cc (i+1) : ℝ) * Real.sqrt (D i) * Real.sqrt (n + 1) / (n - 1) :=
    Finset.sum_le_sum fun i _ => pair i
  rw [← Finset.sum_div, ← Finset.sum_mul] at S
  have DS : ∑ i, D i = (n + 1) * r := by
    rw [hD, hr, hn]
    simp only [Fin.sum_univ_three, show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl,
      show (2:Fin 3) + 1 = 0 from rfl]
    unfold nq sq3; ring
  have w := weights_cs D D0
  rw [DS] at w
  have n1 : 0 < n - 1 := by linarith
  have h := mul_le_mul_of_nonneg_right w (Real.sqrt_nonneg (n + 1))
  refine S.trans ((div_le_div_of_nonneg_right h n1.le).trans ?_)
  rw [div_le_iff₀ n1, Real.sqrt_mul (by linarith)]
  have s2 : Real.sqrt (n + 1) * Real.sqrt (n + 1) = n + 1 := Real.mul_self_sqrt (by linarith)
  have e : Real.sqrt 107 * (Real.sqrt (n + 1) * Real.sqrt r) * Real.sqrt (n + 1)
      = Real.sqrt 107 * (n + 1) * Real.sqrt r := by
    linear_combination (Real.sqrt 107 * Real.sqrt r) * s2
  rw [e]
  have s107 : Real.sqrt 107 ≤ 103441 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have c : Real.sqrt 107 * (n + 1) ≤ 531 / 50 * (n - 1) := by
    have := mul_le_mul_of_nonneg_right s107 (by linarith : (0:ℝ) ≤ n + 1)
    linarith
  have := mul_le_mul_of_nonneg_right c (Real.sqrt_nonneg r)
  linarith

lemma zero_part (x y : Fin 3 → ℝ) : Sum6 (fun _ => 0) x y ≤ 531 / 50 * Real.sqrt (sq3 x + sq3 y) := by
  have K1 : ∀ i s, KR (fun _ => 0) i s = 1 := fun i s => by unfold KR nq; simp
  have Q : ∀ (z : Fin 3 → ℝ) i s, Qf (fun _ => 0) z i s = z i ^ 2 := fun z i s => by
    unfold Qf Nf; rw [K1]; simp
  have e : Sum6 (fun _ => 0) x y = ∑ i : Fin 3, (cc (i+1) : ℝ) * Real.sqrt (x i ^ 2 + y i ^ 2) := by
    unfold Sum6 term
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Q, Q, Q, Q, K1, K1, Real.sqrt_one, div_one]
    ring
  have w := weights_cs (fun i => x i ^ 2 + y i ^ 2) (fun i => by positivity)
  have s : ∑ i : Fin 3, (x i ^ 2 + y i ^ 2) = sq3 x + sq3 y := by
    unfold sq3; rw [Fin.sum_univ_three]; ring
  rw [s] at w
  rw [e]
  refine w.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem core (q : Fin 3 → ℤ) (x y : Fin 3 → ℝ) (hx : qz q x = 0) (hy : qz q y = 0) :
    Sum6 q x y ≤ 531 / 50 * Real.sqrt (sq3 x + sq3 y) := by
  by_cases h0 : q = fun _ => 0
  · rw [h0]; exact zero_part x y
  by_cases hi : (77:ℤ) ≤ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2
  · refine high_part q ?_ x y
    unfold nq; exact_mod_cast hi
  rw [not_le] at hi
  obtain ⟨e, he⟩ : ∃ e : Fin 3 → ℤ, e = fun t => if q t < 0 then -1 else 1 := ⟨_, rfl⟩
  have e1 : ∀ t, e t = 1 ∨ e t = -1 := fun t => by rw [he]; dsimp only; split_ifs <;> simp
  have e2 : ∀ t, (e t : ℝ) ^ 2 = 1 := fun t => by rcases e1 t with h | h <;> rw [h] <;> norm_num
  have ab : ∀ t, e t * q t = ((q t).natAbs : ℤ) := fun t => by
    rw [he]; dsimp only; split_ifs with h <;> omega
  obtain ⟨a, ha⟩ : ∃ a, a = (q 0).natAbs := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (q 1).natAbs := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (q 2).natAbs := ⟨_, rfl⟩
  have sqn : ∀ t, (((q t).natAbs : ℕ) : ℤ) ^ 2 = q t ^ 2 := fun t => Int.natAbs_sq (q t)
  have n77 : a ^ 2 + b ^ 2 + c ^ 2 < 77 := by
    have : ((a ^ 2 + b ^ 2 + c ^ 2 : ℕ) : ℤ) < 77 := by
      push_cast
      rw [ha, hb, hc, sqn, sqn, sqn]; exact hi
    exact_mod_cast this
  have npos : 0 < a ^ 2 + b ^ 2 + c ^ 2 := by
    rcases Nat.eq_zero_or_pos (a ^ 2 + b ^ 2 + c ^ 2) with h | h
    swap
    · exact h
    exfalso
    apply h0
    have z : a = 0 ∧ b = 0 ∧ c = 0 := by
      have h1 : a ^ 2 = 0 := by omega
      have h2 : b ^ 2 = 0 := by omega
      have h3 : c ^ 2 = 0 := by omega
      exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2,
        pow_eq_zero_iff two_ne_zero |>.1 h3⟩
    funext t
    obtain ⟨za, zb, zc⟩ := z
    rw [ha, Int.natAbs_eq_zero] at za
    rw [hb, Int.natAbs_eq_zero] at zb
    rw [hc, Int.natAbs_eq_zero] at zc
    fin_cases t
    · exact za
    · exact zb
    · exact zc
  have lt9 : ∀ m : ℕ, m ^ 2 < 77 → m < 9 := fun m h => by
    by_contra c
    have := Nat.pow_le_pow_left (not_lt.1 c) 2
    omega
  have ok := ok_all (lt9 a (by omega)) (lt9 b (by omega)) (lt9 c (by omega))
  unfold okAt at ok
  rw [if_pos ⟨npos, n77⟩, decide_eq_true_eq] at ok
  obtain ⟨q', hq'⟩ : ∃ q' : Fin 3 → ℤ, q' = fun t => e t * q t := ⟨_, rfl⟩
  have q'v : q' = ![(a:ℤ), (b:ℤ), (c:ℤ)] := by
    funext t
    rw [hq']
    fin_cases t
    · simpa [ha] using ab 0
    · simpa [hb] using ab 1
    · simpa [hc] using ab 2
  rw [← q'v] at ok
  obtain ⟨x', hx'⟩ : ∃ x' : Fin 3 → ℝ, x' = fun t => (e t : ℝ) * x t := ⟨_, rfl⟩
  obtain ⟨y', hy'⟩ : ∃ y' : Fin 3 → ℝ, y' = fun t => (e t : ℝ) * y t := ⟨_, rfl⟩
  have orth : ∀ z : Fin 3 → ℝ, qz q z = 0 → qz q' (fun t => (e t : ℝ) * z t) = 0 := by
    intro z hz
    unfold qz at hz ⊢
    rw [hq']; push_cast
    linear_combination hz + ((q 0 : ℝ) * z 0) * e2 0 + ((q 1 : ℝ) * z 1) * e2 1 + ((q 2 : ℝ) * z 2) * e2 2
  have sq : ∀ z : Fin 3 → ℝ, sq3 (fun t => (e t : ℝ) * z t) = sq3 z := by
    intro z
    unfold sq3
    simp only [mul_pow, e2, one_mul]
  have fin := finite_part ok (hx' ▸ orth x hx) (hy' ▸ orth y hy)
  rw [hx', hy', sq, sq] at fin
  refine le_trans (le_of_eq ?_) fin
  have nn : nq q' = nq q := by
    unfold nq; rw [hq']; push_cast
    simp only [mul_pow, e2, one_mul]
  have T : ∀ (i : Fin 3) (s : ℝ), term q' (fun t => (e t : ℝ) * x t) (fun t => (e t : ℝ) * y t) i ((e i : ℝ) * s)
      = term q x y i s := by
    intro i s
    have K : KR q' i ((e i : ℝ) * s) = KR q i s := by
      unfold KR
      rw [nn, hq']; push_cast
      linear_combination (2 * s * (q i : ℝ)) * e2 i
    have Q : ∀ z : Fin 3 → ℝ, Qf q' (fun t => (e t : ℝ) * z t) i ((e i : ℝ) * s) = Qf q z i s := by
      intro z
      unfold Qf
      rw [K]
      congr 1
      unfold Nf
      rw [hq']
      dsimp only
      push_cast
      have a2 := e2 (i+1)
      have i2 := e2 i
      have s0 := e2 0
      have s1 := e2 1
      have s2 := e2 2
      have E : ((e 0 : ℝ) * z 0) ^ 2 + ((e 1 : ℝ) * z 1) ^ 2 + ((e 2 : ℝ) * z 2) ^ 2 = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, s0, s1, s2]; ring
      have A : ((e (i+1) : ℝ) * (q (i+1) : ℝ)) ^ 2 = (q (i+1) : ℝ) ^ 2 := by rw [mul_pow, a2, one_mul]
      have I : ((e i : ℝ) * z i) ^ 2 = z i ^ 2 := by rw [mul_pow, i2, one_mul]
      have X : 2 * ((e i : ℝ) * s) * ((e (i+1) : ℝ) * (q (i+1) : ℝ)) * ((e (i+1) : ℝ) * z (i+1)) * ((e i : ℝ) * z i)
          = 2 * s * (q (i+1) : ℝ) * z (i+1) * z i := by
        have : 2 * ((e i : ℝ) * s) * ((e (i+1) : ℝ) * (q (i+1) : ℝ)) * ((e (i+1) : ℝ) * z (i+1)) * ((e i : ℝ) * z i)
            = (e i : ℝ) ^ 2 * (e (i+1) : ℝ) ^ 2 * (2 * s * (q (i+1) : ℝ) * z (i+1) * z i) := by ring
        rw [this, i2, a2, one_mul, one_mul]
      rw [E, A, I, X]
    unfold term
    rw [K, Q, Q]
  unfold Sum6
  refine Finset.sum_congr rfl fun i => ?_
  intro _
  rcases e1 i with h | h
  · have p := T i 1
    have m := T i (-1)
    rw [h] at p m
    norm_num at p m
    rw [p, m]
  · have p := T i 1
    have m := T i (-1)
    rw [h] at p m
    norm_num at p m
    rw [p, m, add_comm]

lemma sq_perp (Y K : Fin 3 → ℝ) (P N : ℝ) (hP : ∑ t, K t * Y t = P) (hN : ∑ t, K t ^ 2 = N) (N0 : N ≠ 0) :
    ∑ t, (Y t - P / N * K t) ^ 2 = ∑ t, Y t ^ 2 - P ^ 2 / N := by
  have e : ∑ t, (Y t - P / N * K t) ^ 2 = ∑ t, Y t ^ 2 - 2 * (P / N) * ∑ t, K t * Y t + (P / N) ^ 2 * ∑ t, K t ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [e, hP, hN]
  field_simp
  ring

def xr (v : Field) (q : Mode) : Fin 3 → ℝ := fun t => (v q t).re
def yi (v : Field) (q : Mode) : Fin 3 → ℝ := fun t => (v q t).im
def sg (b : Bool) : ℝ := cond b 1 (-1)

lemma em_xy (v : Field) (q : Mode) : em v q = Real.sqrt (sq3 (xr v q) + sq3 (yi v q)) := by
  unfold Jacobs.Geometry.HighSelf.em modeE sq3 xr yi
  congr 1
  simp only [Fin.sum_univ_three, Complex.sq_norm, Complex.normSq_apply]
  ring

lemma KR_mode (i : Fin 3) (b : Bool) (q : Mode) : KR q i (sg b) = modeSq (mm (i, b) + q) := by
  unfold KR nq sg modeSq mm
  cases b <;> fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

theorem Tm_eq (c : Fin 3 → ℂ) {v : Field} (dv : DivFree v) (i : Fin 3) (b : Bool) (q : Mode) :
    Tm (tri c) v (mm (i, b)) q
      = ‖c (i+1)‖ / 2 * Real.sqrt (Qf q (xr v q) i (sg b) + Qf q (yi v q) i (sg b)) / Real.sqrt (KR q i (sg b)) := by
  unfold Tm Jacobs.Geometry.Pair.Tp
  rw [← kv_add, vE_tri]
  obtain ⟨k, hk⟩ : ∃ k : Mode, k = mm (i, b) + q := ⟨_, rfl⟩
  rw [← hk]
  have nk : ‖kv k‖ = Real.sqrt (KR q i (sg b)) := by
    rw [KR_mode, ← hk, ← norm_kv_sq, Real.sqrt_sq (norm_nonneg _)]
  by_cases h0 : k = 0
  · have z : KR q i (sg b) = 0 := by rw [KR_mode, ← hk, h0]; simp [modeSq]
    have z' : ‖kv k‖ = 0 := by rw [nk, z, Real.sqrt_zero]
    rw [z', z, Real.sqrt_zero, div_zero, div_zero]
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = (cond b (c (i + 1)) (star (c (i + 1)))) / 2 := ⟨_, rfl⟩
  have zn : ‖z‖ = ‖c (i+1)‖ / 2 := by rw [hz]; exact norm_zb _ _
  obtain ⟨w, hw⟩ : ∃ w : C3, w = vE (v q) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : C3, Y = ((q (i+1) : ℤ) : ℂ) • w
      + (((sg b : ℝ) : ℂ) * v q i) • EuclideanSpace.single (i+1) (1:ℂ) := ⟨_, rfl⟩
  have ne : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have mz : mm (i, b) (i+1) = 0 := Pi.single_eq_of_ne (ne i) _
  have kq : k (i+1) = q (i+1) := by rw [hk, Pi.add_apply, mz, zero_add]
  have ksum : ∑ t, ((k t : ℤ) : ℂ) * v q t = ((sg b : ℝ) : ℂ) * v q i := by
    have d := dv q
    have s : ∑ t, ((k t : ℤ) : ℂ) * v q t = ∑ t, ((mm (i, b) t : ℤ) : ℂ) * v q t + ∑ t, ((q t : ℤ) : ℂ) * v q t := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [hk, Pi.add_apply]; push_cast; ring
    rw [s, d, add_zero, Finset.sum_eq_single i]
    · unfold mm sg; cases b <;> simp
    · intro j _ hj
      unfold mm; rw [Pi.single_eq_of_ne hj]; simp
    · simp
  have pv : pairv (kv k) (z • EuclideanSpace.single (i+1) (1:ℂ)) w = z • Y := by
    unfold Jacobs.Geometry.Pair.pairv
    have a1 : ⟪kv k, z • EuclideanSpace.single (i+1) (1:ℂ)⟫ = z * ((q (i+1) : ℤ) : ℂ) := by
      rw [inner_smul_right, EuclideanSpace.inner_single_right, one_mul, kv_apply, map_intCast, kq]
    have a2 : ⟪kv k, w⟫ = ((sg b : ℝ) : ℂ) * v q i := by rw [hw, inner_kv, ksum]
    rw [a1, a2, hY, smul_add, smul_smul, smul_smul, smul_smul, mul_comm z (((sg b : ℝ) : ℂ) * v q i)]
  rw [← hz, ← hw, pv, Jacobs.Geometry.Pair.pr_smul, norm_smul, zn]
  have main : ‖pr (kv k) Y‖ = Real.sqrt (Qf q (xr v q) i (sg b) + Qf q (yi v q) i (sg b)) := by
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = KR q i (sg b) := ⟨_, rfl⟩
    have Npos : 0 < N := by
      rw [hN, KR_mode, ← hk, ← norm_kv_sq]
      refine pow_pos (norm_pos_iff.2 fun c => h0 ?_) 2
      funext t
      have := congrArg (fun u : C3 => u t) c
      simpa using this
    have spm : sg b = 1 ∨ sg b = -1 := by cases b <;> simp [sg]
    have KN : ∑ t, ((k t : ℤ) : ℝ) ^ 2 = N := by
      rw [hN, KR_mode, ← hk]; rfl
    obtain ⟨Yr, hYr⟩ : ∃ Yr : Fin 3 → ℝ, Yr = fun t => (q (i+1) : ℝ) * xr v q t + if t = i+1 then sg b * xr v q i else 0 := ⟨_, rfl⟩
    obtain ⟨Yim, hYim⟩ : ∃ Yim : Fin 3 → ℝ, Yim = fun t => (q (i+1) : ℝ) * yi v q t + if t = i+1 then sg b * yi v q i else 0 := ⟨_, rfl⟩
    have comp : ∀ t, Y t = (Yr t : ℂ) + (Yim t : ℂ) * Complex.I := by
      intro t
      have r : ∀ u : ℂ, (u.re : ℂ) + (u.im : ℂ) * Complex.I = u := Complex.re_add_im
      rw [hY, hYr, hYim, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, EuclideanSpace.single_apply, hw, vE_apply]
      unfold xr yi
      dsimp only
      split_ifs
      · simp only [smul_eq_mul, mul_one]
        push_cast
        linear_combination (-((q (i+1) : ℤ) : ℂ)) * r (v q t) - ((sg b : ℝ) : ℂ) * r (v q i)
      · simp only [smul_eq_mul, mul_zero, add_zero]
        push_cast
        linear_combination (-((q (i+1) : ℤ) : ℂ)) * r (v q t)
    have dotq : ∀ z' : Fin 3 → ℝ, qz q z' = 0 →
        ∑ t, ((k t : ℤ) : ℝ) * ((q (i+1) : ℝ) * z' t + if t = i+1 then sg b * z' i else 0)
          = 2 * sg b * (q (i+1) : ℝ) * z' i := by
      intro z' hz'
      unfold qz at hz'
      rw [hk]
      unfold sg mm
      cases b <;> fin_cases i <;> simp [Fin.sum_univ_three, Pi.single_apply, show (0:Fin 3) + 1 = 1 from rfl,
        show (1:Fin 3) + 1 = 2 from rfl, show (2:Fin 3) + 1 = 0 from rfl]
      all_goals first
        | linear_combination (q 1 : ℝ) * hz'
        | linear_combination (q 2 : ℝ) * hz'
        | linear_combination (q 0 : ℝ) * hz'
    have dre : qz q (xr v q) = 0 := by
      have h := congrArg Complex.re (dv q)
      simp only [Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
        zero_mul, sub_zero, Complex.zero_re] at h
      exact h
    have dim : qz q (yi v q) = 0 := by
      have h := congrArg Complex.im (dv q)
      simp only [Fin.sum_univ_three, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
        zero_mul, add_zero, Complex.zero_im] at h
      exact h
    have Pr : ∑ t, ((k t : ℤ) : ℝ) * Yr t = 2 * sg b * (q (i+1) : ℝ) * xr v q i := by
      rw [hYr]; exact dotq _ dre
    have Pim : ∑ t, ((k t : ℤ) : ℝ) * Yim t = 2 * sg b * (q (i+1) : ℝ) * yi v q i := by
      rw [hYim]; exact dotq _ dim
    have ipk : ⟪kv k, Y⟫ = (((2 * sg b * (q (i+1) : ℝ) * xr v q i : ℝ)) : ℂ)
        + (((2 * sg b * (q (i+1) : ℝ) * yi v q i : ℝ)) : ℂ) * Complex.I := by
      have e : ⟪kv k, Y⟫ = ∑ t, ((k t : ℤ) : ℂ) * Y t := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [RCLike.inner_apply, kv_apply, map_intCast, mul_comm]
      rw [e, ← Pr, ← Pim]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [comp]; ring
    have nk2 : ((‖kv k‖ : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
      have : ‖kv k‖ ^ 2 = N := by rw [norm_kv_sq, hN, KR_mode, ← hk]
      exact_mod_cast this
    have sq : ‖pr (kv k) Y‖ ^ 2 = (∑ t, (Yr t - (2 * sg b * (q (i+1) : ℝ) * xr v q i) / N * (k t : ℝ)) ^ 2)
        + ∑ t, (Yim t - (2 * sg b * (q (i+1) : ℝ) * yi v q i) / N * (k t : ℝ)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      have e : (pr (kv k) Y) t = ((Yr t - (2 * sg b * (q (i+1) : ℝ) * xr v q i) / N * (k t : ℝ) : ℝ) : ℂ)
          + ((Yim t - (2 * sg b * (q (i+1) : ℝ) * yi v q i) / N * (k t : ℝ) : ℝ) : ℂ) * Complex.I := by
        unfold Jacobs.Geometry.Pair.pr
        rw [PiLp.sub_apply, PiLp.smul_apply, kv_apply, comp, ipk, nk2, smul_eq_mul]
        push_cast
        ring
      rw [e, Complex.sq_norm, Complex.normSq_add_mul_I]
    have e1 := sq_perp Yr (fun t => (k t : ℝ)) _ N Pr KN Npos.ne'
    have e2 := sq_perp Yim (fun t => (k t : ℝ)) _ N Pim KN Npos.ne'
    have len : ∀ z' : Fin 3 → ℝ, ∑ t, ((q (i+1) : ℝ) * z' t + if t = i+1 then sg b * z' i else 0) ^ 2
        - (2 * sg b * (q (i+1) : ℝ) * z' i) ^ 2 / N = Qf q z' i (sg b) := by
      intro z'
      have s2 : sg b ^ 2 = 1 := by rcases spm with h | h <;> rw [h] <;> norm_num
      have l : ∑ t : Fin 3, ((q (i+1) : ℝ) * z' t + if t = i + 1 then sg b * z' i else 0) ^ 2
          = (q (i+1) : ℝ) ^ 2 * (z' 0 ^ 2 + z' 1 ^ 2 + z' 2 ^ 2) + z' i ^ 2
            + 2 * sg b * (q (i+1) : ℝ) * z' (i+1) * z' i := by
        cases b <;> fin_cases i <;> simp [sg, Fin.sum_univ_three, show (0:Fin 3) + 1 = 1 from rfl,
          show (1:Fin 3) + 1 = 2 from rfl, show (2:Fin 3) + 1 = 0 from rfl] <;> ring
      have p : (2 * sg b * (q (i+1) : ℝ) * z' i) ^ 2 = 4 * (q (i+1) : ℝ) ^ 2 * z' i ^ 2 := by
        linear_combination (4 * (q (i+1) : ℝ) ^ 2 * z' i ^ 2) * s2
      rw [l, p]
      unfold Qf Nf
      rw [← hN]
      field_simp
    have total : ‖pr (kv k) Y‖ ^ 2 = Qf q (xr v q) i (sg b) + Qf q (yi v q) i (sg b) := by
      rw [sq, e1, e2, hYr, hYim, len, len]
    rw [← total, Real.sqrt_sq (norm_nonneg _)]
  rw [main, nk]

def Box (c : Fin 3 → ℂ) (ρ : ℝ) : Prop := ‖c 0‖ ≤ 7 * ρ ∧ ‖c 1‖ ≤ 7 * ρ ∧ ‖c 2‖ ≤ 3 * ρ

lemma box_cc {c : Fin 3 → ℂ} {ρ : ℝ} (B : Box c ρ) (a : Fin 3) : ‖c a‖ ≤ (cc a : ℝ) * ρ := by
  obtain ⟨h0, h1, h2⟩ := B
  fin_cases a
  · simpa [cc] using h0
  · simpa [cc] using h1
  · simpa [cc] using h2

theorem six_le {c : Fin 3 → ℂ} {ρ : ℝ} (ρ0 : 0 ≤ ρ) (B : Box c ρ) {v : Field} (dv : DivFree v) (q : Mode) :
    ∑ x : Fin 3 × Bool, Tm (tri c) v (mm x) q ≤ 1062 / 100 * ρ * em v q := by
  have dre : qz q (xr v q) = 0 := by
    have h := congrArg Complex.re (dv q)
    simp only [Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
      zero_mul, sub_zero, Complex.zero_re] at h
    exact h
  have dim : qz q (yi v q) = 0 := by
    have h := congrArg Complex.im (dv q)
    simp only [Fin.sum_univ_three, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      zero_mul, add_zero, Complex.zero_im] at h
    exact h
  have C := core q (xr v q) (yi v q) dre dim
  rw [← em_xy] at C
  have each : ∀ x : Fin 3 × Bool, Tm (tri c) v (mm x) q ≤ ρ * term q (xr v q) (yi v q) x.1 (sg x.2) := by
    intro x
    obtain ⟨i, b⟩ := x
    rw [Tm_eq c dv]
    unfold term
    have h := box_cc B (i+1)
    have s := Real.sqrt_nonneg (Qf q (xr v q) i (sg b) + Qf q (yi v q) i (sg b))
    have d := Real.sqrt_nonneg (KR q i (sg b))
    rw [mul_div_assoc', ← mul_assoc]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ s) d
    have e : ρ * ((cc (i+1) : ℝ) / 2) = (cc (i+1) : ℝ) * ρ / 2 := by ring
    rw [e]; exact div_le_div_of_nonneg_right h zero_le_two
  refine (Finset.sum_le_sum fun x _ => each x).trans ?_
  have e : ∑ x : Fin 3 × Bool, ρ * term q (xr v q) (yi v q) x.1 (sg x.2) = ρ * Sum6 q (xr v q) (yi v q) := by
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    unfold Sum6
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fintype.sum_bool]; rfl
  rw [e]
  have h := mul_le_mul_of_nonneg_left C ρ0
  have n : (531:ℝ) / 50 = 1062 / 100 := by norm_num
  rw [n] at h
  linarith

theorem NN_sharp {c : Fin 3 → ℂ} {ρ : ℝ} (ρ0 : 0 ≤ ρ) (B : Box c ρ) {v : Field} (dv : DivFree v)
    (sv : Summable (em v)) : NN (tri c) v ≤ 1062 / 100 * ρ * ∑' k, em v k := by
  have s := sNN (se_tri c) sv
  have sw : Summable fun p : Mode × Mode => Tm (tri c) v p.2 p.1 := (Equiv.prodComm Mode Mode).summable_iff.2 s
  have e1 : NN (tri c) v = ∑' p : Mode × Mode, Tm (tri c) v p.2 p.1 := by
    unfold NN
    exact ((Equiv.prodComm Mode Mode).tsum_eq fun z => Tm (tri c) v z.1 z.2).symm
  have inner : ∀ q, ∑' p, Tm (tri c) v p q = ∑ x : Fin 3 × Bool, Tm (tri c) v (mm x) q := by
    intro q
    have zero : ∀ p ∉ Jacobs.Geometry.Cyclic.six, Tm (tri c) v p q = 0 := by
      intro p hp
      unfold Tm
      have z : vE (tri c p) = 0 := by rw [tri_out hp]; rfl
      rw [z]; exact Tp_zero _ _ _
    rw [tsum_eq_sum (s := Jacobs.Geometry.Cyclic.six) zero]
    unfold Jacobs.Geometry.Cyclic.six
    exact Finset.sum_image fun a _ b _ h => mm_inj h
  rw [e1, sw.tsum_prod, ← tsum_mul_left]
  have so : Summable fun q => ∑' p, Tm (tri c) v p q := sw.prod
  refine so.tsum_le_tsum (fun q => ?_) (sv.mul_left _)
  rw [inner]
  exact six_le ρ0 B dv q

def qs : Mode := ![2, 1, 0]
def vs : Field := fun k => if k = qs then ![-1, 2, 0] else 0

lemma vs_div : DivFree vs := by
  intro k
  unfold vs
  by_cases h : k = qs
  · rw [if_pos h, h]; simp [qs, Fin.sum_univ_three]
  · rw [if_neg h]; simp

theorem sharp_below : 10617 / 1000 * em vs qs ≤ ∑ x : Fin 3 × Bool,
      Tm (tri (fun a => ((cc a : ℤ) : ℂ))) vs (mm x) qs ∧ 0 < em vs qs := by
  have x : xr vs qs = ![-1, 2, 0] := by
    funext t; unfold xr vs; rw [if_pos rfl]; fin_cases t <;> simp
  have y : yi vs qs = ![0, 0, 0] := by
    funext t; unfold yi vs; rw [if_pos rfl]; fin_cases t <;> simp
  have e5 : em vs qs = Real.sqrt 5 := by
    rw [em_xy, x, y]; congr 1; simp [sq3]; norm_num
  have n : ∀ a : Fin 3, ‖((cc a : ℤ) : ℂ)‖ = (cc a : ℝ) := by
    intro a
    rw [Complex.norm_intCast, abs_of_nonneg (cc_nn a)]
  have s5 : Real.sqrt 5 ≤ 2236068 / 1000000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  refine ⟨?_, by rw [e5]; positivity⟩
  have T : ∀ (i : Fin 3) (b : Bool) (Q K r : ℝ), Qf qs ![-1, 2, 0] i (sg b) + Qf qs ![0, 0, 0] i (sg b) = Q →
      KR qs i (sg b) = K → 0 < K → 0 ≤ r → r ^ 2 * K ≤ Q →
      (cc (i+1) : ℝ) / 2 * r ≤ Tm (tri (fun a => ((cc a : ℤ) : ℂ))) vs (mm (i, b)) qs := by
    intro i b Q K r hQ hK K0 r0 h
    rw [Tm_eq _ vs_div, x, y, hQ, hK, n, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (cc_nn _) zero_le_two)
    rw [le_div_iff₀ (Real.sqrt_pos.2 K0), ← Real.sqrt_sq r0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt h
  have ev : ∀ (i : Fin 3) (b : Bool), Qf qs ![-1, 2, 0] i (sg b) + Qf qs ![0, 0, 0] i (sg b)
      = Qf qs ![-1, 2, 0] i (sg b) := by
    intro i b
    have z : Qf qs ![0, 0, 0] i (sg b) = 0 := by
      unfold Qf Nf; fin_cases i <;> simp
    rw [z, add_zero]
  have v : ∀ (i : Fin 3) (b : Bool) (Q K : ℝ), KR qs i (sg b) = K → Qf qs ![-1, 2, 0] i (sg b) = Q →
      ∀ r : ℝ, 0 < K → 0 ≤ r → r ^ 2 * K ≤ Q →
      (cc (i+1) : ℝ) / 2 * r ≤ Tm (tri (fun a => ((cc a : ℤ) : ℂ))) vs (mm (i, b)) qs :=
    fun i b Q K hK hQ r K0 r0 h => T i b Q K r (by rw [ev, hQ]) hK K0 r0 h
  have t1 := v 0 true (8/5) 10 (by simp [KR, nq, qs, sg]; norm_num)
    (by simp [Qf, Nf, KR, nq, qs, sg, show (0:Fin 3) + 1 = 1 from rfl]; norm_num) (2/5) (by norm_num) (by norm_num) (by norm_num)
  have t2 := v 0 false 8 2 (by simp [KR, nq, qs, sg]; norm_num)
    (by simp [Qf, Nf, KR, nq, qs, sg, show (0:Fin 3) + 1 = 1 from rfl]; norm_num) 2 (by norm_num) (by norm_num) (by norm_num)
  have t3 := v 1 true 4 8 (by simp [KR, nq, qs, sg]; norm_num)
    (by simp [Qf, Nf, KR, nq, qs, sg, show (1:Fin 3) + 1 = 2 from rfl]; norm_num) (707106/1000000) (by norm_num) (by norm_num) (by norm_num)
  have t4 := v 1 false 4 4 (by simp [KR, nq, qs, sg]; norm_num)
    (by simp [Qf, Nf, KR, nq, qs, sg, show (1:Fin 3) + 1 = 2 from rfl]; norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
  have t5 := v 2 true 20 6 (by simp [KR, nq, qs, sg]; norm_num)
    (by simp [Qf, Nf, KR, nq, qs, sg, show (2:Fin 3) + 1 = 0 from rfl]; norm_num) (1825741/1000000) (by norm_num) (by norm_num) (by norm_num)
  have t6 := v 2 false 20 6 (by simp [KR, nq, qs, sg]; norm_num)
    (by simp [Qf, Nf, KR, nq, qs, sg, show (2:Fin 3) + 1 = 0 from rfl]; norm_num) (1825741/1000000) (by norm_num) (by norm_num) (by norm_num)
  have c1 : (cc ((0:Fin 3)+1) : ℝ) = 7 := by simp [cc, show (0:Fin 3) + 1 = 1 from rfl]
  have c2 : (cc ((1:Fin 3)+1) : ℝ) = 3 := by simp [cc, show (1:Fin 3) + 1 = 2 from rfl]
  have c3 : (cc ((2:Fin 3)+1) : ℝ) = 7 := by simp [cc, show (2:Fin 3) + 1 = 0 from rfl]
  rw [c1] at t1 t2
  rw [c2] at t3 t4
  rw [c3] at t5 t6
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [Fintype.sum_bool]
  rw [e5]
  have h := mul_le_mul_of_nonneg_left s5 (by norm_num : (0:ℝ) ≤ 10617 / 1000)
  linarith

end Jacobs.Geometry.Sharp

#print axioms Jacobs.Geometry.Sharp.NN_sharp
#print axioms Jacobs.Geometry.Sharp.sharp_below
