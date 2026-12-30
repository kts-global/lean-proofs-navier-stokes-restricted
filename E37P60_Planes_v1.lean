import E37P59_Persist_v1

set_option linter.all false
set_option maxHeartbeats 1600000

open MeasureTheory Set Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic Jacobs.Geometry.Lady Jacobs.Geometry.Agmon Jacobs.Geometry.Fluct
open Jacobs.Geometry.Slab
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Planes

open _root_.Classical

variable {f h : Field}

def cross (a b : Mode) : Mode :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

def nsq (k : Mode) : ℤ := k 0 * k 0 + k 1 * k 1 + k 2 * k 2

lemma dot3 (d k : Mode) : dot d k = k 0 * d 0 + k 1 * d 1 + k 2 * d 2 := by
  simp [dot, Fin.sum_univ_three]

lemma dot_sub (d a b : Mode) : dot d (a - b) = dot d a - dot d b := by
  simp only [dot3, Pi.sub_apply]; ring

lemma cross0 (a b : Mode) : cross a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
lemma cross1 (a b : Mode) : cross a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
lemma cross2 (a b : Mode) : cross a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma ext3 {a b : Mode} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  funext i; fin_cases i <;> assumption

lemma cross_self (a : Mode) : cross a a = 0 := by
  apply ext3 <;> simp only [cross0, cross1, cross2, Pi.zero_apply] <;> ring

lemma cross_swap (a b : Mode) : cross b a = -cross a b := by
  apply ext3 <;> simp only [cross0, cross1, cross2, Pi.neg_apply] <;> ring

lemma cross_neg (a b : Mode) : cross a (-b) = -cross a b := by
  apply ext3 <;> simp only [cross0, cross1, cross2, Pi.neg_apply] <;> ring

lemma cross_sub (a b c : Mode) : cross a (b - c) = cross a b - cross a c := by
  apply ext3 <;> simp only [cross0, cross1, cross2, Pi.sub_apply] <;> ring

lemma cross_zero_iff (a b : Mode) : cross a b = 0 ↔
    a 1 * b 2 = a 2 * b 1 ∧ a 2 * b 0 = a 0 * b 2 ∧ a 0 * b 1 = a 1 * b 0 := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [cross0, cross1, cross2, Pi.zero_apply] at h0 h1 h2
    exact ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1, sub_eq_zero.1 h2⟩
  · rintro ⟨h0, h1, h2⟩
    apply ext3 <;> simp only [cross0, cross1, cross2, Pi.zero_apply]
    exacts [sub_eq_zero.2 h0, sub_eq_zero.2 h1, sub_eq_zero.2 h2]

lemma par_rel {a b : Mode} (h : cross a b = 0) (i j : Fin 3) : b j * a i = a j * b i := by
  obtain ⟨h0, h1, h2⟩ := (cross_zero_iff a b).1 h
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma par_trans {a b c : Mode} (hab : cross a b = 0) (hbc : cross b c = 0) (hb : b ≠ 0) :
    cross a c = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := Function.ne_iff.1 hb
  have hcb : cross c b = 0 := by rw [cross_swap, hbc, neg_zero]
  have h1 : ∀ i, b j * a i = a j * b i := fun i => par_rel hab i j
  have h2 : ∀ i, b j * c i = c j * b i := fun i => par_rel hcb i j
  have key : ∀ i k, a i * c k = a k * c i := by
    intro i k
    have z : (b j) ^ 2 * (a i * c k - a k * c i) = 0 := by
      have e : (b j) ^ 2 * (a i * c k - a k * c i)
          = (b j * a i) * (b j * c k) - (b j * a k) * (b j * c i) := by ring
      rw [e, h1 i, h2 k, h1 k, h2 i]; ring
    rcases mul_eq_zero.1 z with q | q
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 q) hj
    · linarith
  exact (cross_zero_iff a c).2 ⟨key 1 2, key 2 0, key 0 1⟩

lemma bac (n a b : Mode) : cross n (cross a b) = fun i => dot n b * a i - dot n a * b i := by
  apply ext3 <;> simp only [cross0, cross1, cross2, dot3] <;> ring

lemma nsq_nonneg (k : Mode) : 0 ≤ nsq k := by
  unfold nsq
  nlinarith [mul_self_nonneg (k 0), mul_self_nonneg (k 1), mul_self_nonneg (k 2)]

lemma sq_le_nsq (k : Mode) (i : Fin 3) : k i * k i ≤ nsq k := by
  unfold nsq
  have h0 := mul_self_nonneg (k 0)
  have h1 := mul_self_nonneg (k 1)
  have h2 := mul_self_nonneg (k 2)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

lemma nsq_pos {k : Mode} (h : k ≠ 0) : 0 < nsq k := by
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := Function.ne_iff.1 h
  have : 0 < k j * k j := mul_self_pos.2 hj
  exact this.trans_le (sq_le_nsq k j)

lemma modeSq_nsq (k : Mode) : modeSq k = (nsq k : ℝ) := by
  unfold modeSq nsq; rw [Fin.sum_univ_three]; push_cast; ring

abbrev NZ := {n : Mode // n ≠ 0}

def psetoid : Setoid NZ :=
  ⟨fun a b => cross a.1 b.1 = 0, ⟨fun a => cross_self _,
    fun h => by rw [cross_swap, h, neg_zero],
    fun {x y z} h1 h2 => par_trans h1 h2 y.2⟩⟩

def Plane := Quotient psetoid

def rep (c : Plane) : Mode := (Quotient.out (s := psetoid) c).1
lemma rep_ne (c : Plane) : rep c ≠ 0 := (Quotient.out (s := psetoid) c).2
def mk (n : Mode) (h : n ≠ 0) : Plane := Quotient.mk psetoid ⟨n, h⟩
lemma mk_rep (c : Plane) : mk (rep c) (rep_ne c) = c := Quotient.out_eq (s := psetoid) c
lemma mk_eq {a b : Mode} (ha : a ≠ 0) (hb : b ≠ 0) : mk a ha = mk b hb ↔ cross a b = 0 :=
  ⟨fun h => Quotient.exact (s := psetoid) h, fun h => Quotient.sound (s := psetoid) h⟩
lemma eq_mk {c : Plane} {n : Mode} (h : n ≠ 0) : c = mk n h ↔ cross (rep c) n = 0 := by
  conv_lhs => rw [← mk_rep c]
  exact mk_eq _ _

def onP (c : Plane) (k : Mode) : Prop := dot (rep c) k = 0

instance (c : Plane) : DecidablePred (onP c) := fun k => by unfold onP; infer_instance

lemma dot_par {m n k : Mode} (hm : m ≠ 0) (hn : n ≠ 0) (h : cross m n = 0) :
    dot m k = 0 ↔ dot n k = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, n j ≠ 0 := Function.ne_iff.1 hn
  have r := fun i => par_rel h i j
  have mj : m j ≠ 0 := by
    intro z
    apply hm
    funext i
    have := r i
    rw [z, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left hj
  have e : n j * dot m k = m j * dot n k := by
    simp only [dot3]
    linear_combination (k 0) * r 0 + (k 1) * r 1 + (k 2) * r 2
  constructor
  · intro z
    rw [z, mul_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left mj
  · intro z
    rw [z, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_left hj

lemma onP_mk {n k : Mode} (h : n ≠ 0) : onP (mk n h) k ↔ dot n k = 0 := by
  have : cross (rep (mk n h)) n = 0 := (eq_mk h).1 rfl
  exact dot_par (rep_ne _) h this

lemma onP_neg (c : Plane) (k : Mode) : onP c (-k) ↔ onP c k := by
  unfold onP; rw [dot_neg]; exact neg_eq_zero

lemma onP_sub {c : Plane} {a b : Mode} (ha : onP c a) (hb : onP c b) : onP c (a - b) := by
  unfold onP at *; rw [dot_sub, ha, hb, sub_zero]

def proj (c : Plane) (f : Field) : Field := res (onP c) f

lemma good_proj (G : Good f) (c : Plane) : Good (proj c f) := good_res G _ (onP_neg c)

def term (f : Field) (p : Mode × Mode) : ℝ :=
  ((2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * tri3 (vort f) f (vort f) p)).re

def amp (f : Field) (k : Mode) : ℝ := Real.sqrt (waveSq k * modeE f k)

def X (f : Field) (p : Mode × Mode) : ℝ := amp f p.1 * amp f p.2 * amp f (p.1 - p.2)

lemma modeE_nn' (f : Field) (k : Mode) : 0 ≤ modeE f k := Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma waveSq_nn' (k : Mode) : 0 ≤ waveSq k := by
  unfold waveSq; rw [modeSq_nsq]
  exact mul_nonneg (by positivity) (by exact_mod_cast nsq_nonneg k)
lemma amp_nn (f : Field) (k : Mode) : 0 ≤ amp f k := Real.sqrt_nonneg _
lemma amp_sq (f : Field) (k : Mode) : amp f k ^ 2 = waveSq k * modeE f k :=
  Real.sq_sqrt (mul_nonneg (waveSq_nn' k) (modeE_nn' f k))
lemma X_nn (f : Field) (p : Mode × Mode) : 0 ≤ X f p :=
  mul_nonneg (mul_nonneg (amp_nn _ _) (amp_nn _ _)) (amp_nn _ _)

lemma vort_le (f : Field) (k : Mode) : modeE (vort f) k ≤ modeSq k * modeE f k := by
  unfold modeE modeSq
  simp only [Fin.sum_univ_three, vort, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, norm_mul, Complex.norm_I, one_mul, Complex.sq_norm,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, one_mul, zero_mul, sub_zero,
    zero_sub, zero_add, add_zero, neg_mul_neg]
  nlinarith [sq_nonneg ((k 0 : ℝ) * (f k 0).re + (k 1 : ℝ) * (f k 1).re + (k 2 : ℝ) * (f k 2).re),
    sq_nonneg ((k 0 : ℝ) * (f k 0).im + (k 1 : ℝ) * (f k 1).im + (k 2 : ℝ) * (f k 2).im)]

lemma tri3_fac (f : Field) (p : Mode × Mode) : tri3 (vort f) f (vort f) p
    = (∑ i, vort f p.2 i * (((p.1 - p.2) i : ℤ) : ℂ))
      * ∑ a, star (vort f p.1 a) * f (p.1 - p.2) a := by
  unfold tri3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma term_collinear (f : Field) (p : Mode × Mode) (h : cross p.1 p.2 = 0) : term f p = 0 := by
  have z : (∑ i, vort f p.2 i * (((p.1 - p.2) i : ℤ) : ℂ)) = 0 := by
    obtain ⟨h0, h1, h2⟩ := (cross_zero_iff _ _).1 h
    have c0 : ((p.1 1 : ℤ) : ℂ) * (p.2 2 : ℂ) = (p.1 2 : ℂ) * (p.2 1 : ℂ) := by exact_mod_cast h0
    have c1 : ((p.1 2 : ℤ) : ℂ) * (p.2 0 : ℂ) = (p.1 0 : ℂ) * (p.2 2 : ℂ) := by exact_mod_cast h1
    have c2 : ((p.1 0 : ℤ) : ℂ) * (p.2 1 : ℂ) = (p.1 1 : ℂ) * (p.2 0 : ℂ) := by exact_mod_cast h2
    simp only [Fin.sum_univ_three, vort, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Pi.sub_apply, Int.cast_sub]
    linear_combination (Complex.I * f p.2 0) * c0 + (Complex.I * f p.2 1) * c1
      + (Complex.I * f p.2 2) * c2
  unfold term
  rw [tri3_fac, z]
  simp

lemma norm_term (f : Field) (p : Mode × Mode) :
    ‖(2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * tri3 (vort f) f (vort f) p)‖ ≤ X f p := by
  obtain ⟨k, hk⟩ : ∃ k, k = p.1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = p.2 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = p.1 - p.2 := ⟨_, rfl⟩
  have pi0 := Real.pi_pos
  have n1 : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg pi0.le]
    norm_num
  have n2 : ‖(((4 * π ^ 2 : ℝ)) : ℂ)‖ = 4 * π ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have A : ‖∑ i, vort f q i * ((r i : ℤ) : ℂ)‖ ≤ √(modeE (vort f) q) * √(modeSq r) := by
    refine (norm_sum_le _ _).trans ?_
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖vort f q i‖) (fun i => |(r i : ℝ)|)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (this.trans (le_of_eq ?_))
    · rw [norm_mul, Complex.norm_intCast]
    · unfold modeE modeSq
      simp only [sq_abs]
  have B : ‖∑ a, star (vort f k a) * f r a‖ ≤ √(modeE (vort f) k) * √(modeE f r) := by
    refine (norm_sum_le _ _).trans ?_
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖vort f k a‖) (fun a => ‖f r a‖)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_)) this
    rw [norm_mul, norm_star]
  have m0 : ∀ n : Mode, 0 ≤ modeSq n := fun n => by
    rw [modeSq_nsq]; exact_mod_cast nsq_nonneg n
  have V : ∀ n : Mode, √(modeE (vort f) n) ≤ √(modeSq n * modeE f n) := fun n =>
    Real.sqrt_le_sqrt (vort_le f n)
  have ampe : ∀ n : Mode, amp f n = 2 * π * √(modeSq n * modeE f n) := by
    intro n
    unfold amp waveSq
    rw [show 4 * π ^ 2 * modeSq n * modeE f n = (2 * π) ^ 2 * (modeSq n * modeE f n) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have C : √(modeSq r) * √(modeE f r) = √(modeSq r * modeE f r) := (Real.sqrt_mul (m0 r) _).symm
  unfold X
  rw [tri3_fac, ← hr, ← hk, ← hq, norm_mul, n1, norm_mul, n2, norm_mul, ampe, ampe, ampe]
  have prod : ‖∑ i, vort f q i * ((r i : ℤ) : ℂ)‖ * ‖∑ a, star (vort f k a) * f r a‖
      ≤ √(modeSq q * modeE f q) * √(modeSq k * modeE f k) * √(modeSq r * modeE f r) := by
    refine (mul_le_mul A B (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans ?_
    have e : √(modeE (vort f) q) * √(modeSq r) * (√(modeE (vort f) k) * √(modeE f r))
        = √(modeE (vort f) q) * √(modeE (vort f) k) * (√(modeSq r) * √(modeE f r)) := by ring
    rw [e, C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (V q) (V k) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left prod (by positivity)) (by positivity)).trans
    (le_of_eq (by ring))

lemma term_le (f : Field) (p : Mode × Mode) : |term f p| ≤ X f p :=
  (Complex.abs_re_le_norm _).trans (norm_term f p)

lemma summ_sq (G : Good f) : Summable fun k => amp f k ^ 2 := by
  simpa only [amp_sq] using summable_grad (i2 G)

lemma tsum_sq (f : Field) : ∑' k, amp f k ^ 2 = gradSq f := by
  unfold gradSq; simp only [amp_sq]

lemma summ_amp (G : Good f) : Summable (amp f) := by
  have h3 : InHs (2 + 1) f := by norm_num; exact i3 G
  have s : ∀ i a, Summable fun k => ‖dF i f k a‖ := fun i a => summ_coeff (inHs_dF h3 i) a
  have S : Summable fun k => ∑ i, ∑ a, ‖dF i f k a‖ :=
    summable_sum fun i _ => summable_sum fun a _ => s i a
  refine Summable.of_nonneg_of_le (fun k => amp_nn f k) (fun k => ?_) S
  have e : ∑ i, ∑ a, ‖dF i f k a‖ = 2 * π * ((∑ i, |((k i : ℤ) : ℝ)|) * ∑ a, ‖f k a‖) := by
    simp only [norm_dF]
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  have s1 : modeSq k ≤ (∑ i, |((k i : ℤ) : ℝ)|) ^ 2 := by
    unfold modeSq
    have := Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun i => |((k i : ℤ) : ℝ)|)
      (fun i _ => abs_nonneg _)
    simpa only [sq_abs] using this
  have s2 : modeE f k ≤ (∑ a, ‖f k a‖) ^ 2 :=
    Finset.sum_sq_le_sq_sum_of_nonneg fun a _ => norm_nonneg _
  have m0 : 0 ≤ modeSq k := by rw [modeSq_nsq]; exact_mod_cast nsq_nonneg k
  have s3 : modeSq k * modeE f k ≤ ((∑ i, |((k i : ℤ) : ℝ)|) * ∑ a, ‖f k a‖) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul s1 s2 (modeE_nn' f k) (sq_nonneg _)
  have n0 : 0 ≤ (∑ i, |((k i : ℤ) : ℝ)|) * ∑ a, ‖f k a‖ :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  unfold amp waveSq
  have pi0 := Real.pi_pos
  refine (Real.sqrt_le_sqrt (show 4 * π ^ 2 * modeSq k * modeE f k
    ≤ (2 * π * ((∑ i, |((k i : ℤ) : ℝ)|) * ∑ a, ‖f k a‖)) ^ 2 by
      rw [mul_pow, mul_assoc]
      refine mul_le_mul (le_of_eq (by ring)) s3 (mul_nonneg m0 (modeE_nn' f k)) (sq_nonneg _))).trans
    (le_of_eq (Real.sqrt_sq (mul_nonneg (by positivity) n0)))

lemma three {z a b : Mode → ℝ} (z0 : ∀ k, 0 ≤ z k) (a0 : ∀ k, 0 ≤ a k) (b0 : ∀ k, 0 ≤ b k)
    (sz : Summable z) (sa : Summable fun k => a k ^ 2) (sb : Summable fun k => b k ^ 2)
    (e : Mode × Mode ≃ Mode × Mode) (σ τ : Mode → Mode ≃ Mode) (F : Mode × Mode → ℝ)
    (hF : ∀ p, F p = z (e p).1 * a (σ (e p).1 (e p).2) * b (τ (e p).1 (e p).2)) :
    Summable F ∧ ∑' p, F p ≤ (∑' k, z k) * ((∑' k, a k ^ 2 + ∑' k, b k ^ 2) / 2) := by
  have F0 : ∀ p, 0 ≤ F p := fun p => by
    rw [hF]; exact mul_nonneg (mul_nonneg (z0 _) (a0 _)) (b0 _)
  have fin : ∀ P : Finset (Mode × Mode),
      ∑ p ∈ P, F p ≤ (∑' k, z k) * ((∑' k, a k ^ 2 + ∑' k, b k ^ 2) / 2) := by
    intro P
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = P.image e := ⟨_, rfl⟩
    have h1 : ∑ p ∈ P, F p = ∑ q ∈ Q, z q.1 * a (σ q.1 q.2) * b (τ q.1 q.2) := by
      rw [hQ, Finset.sum_image (fun x _ y _ h => e.injective h)]
      exact Finset.sum_congr rfl fun p _ => hF p
    have h2 : ∑ q ∈ Q, z q.1 * a (σ q.1 q.2) * b (τ q.1 q.2)
        ≤ ∑ r ∈ Q.image Prod.fst, ∑ s ∈ Q.image Prod.snd, z r * a (σ r s) * b (τ r s) := by
      rw [← Finset.sum_product']
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_)
        (fun q _ _ => mul_nonneg (mul_nonneg (z0 _) (a0 _)) (b0 _))
      exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
    have h3 : ∀ r, ∑ s ∈ Q.image Prod.snd, z r * a (σ r s) * b (τ r s)
        ≤ z r * ((∑' k, a k ^ 2 + ∑' k, b k ^ 2) / 2) := by
      intro r
      simp only [mul_assoc]
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (z0 r)
      have am : ∀ s, a (σ r s) * b (τ r s) ≤ (a (σ r s) ^ 2 + b (τ r s) ^ 2) / 2 := fun s => by
        nlinarith [sq_nonneg (a (σ r s) - b (τ r s))]
      refine (Finset.sum_le_sum fun s _ => am s).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      have A : ∑ s ∈ Q.image Prod.snd, a (σ r s) ^ 2 ≤ ∑' k, a k ^ 2 := by
        have i := (σ r).summable_iff.2 sa
        have t := (σ r).tsum_eq (fun k => a k ^ 2)
        rw [← t]
        exact i.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      have B : ∑ s ∈ Q.image Prod.snd, b (τ r s) ^ 2 ≤ ∑' k, b k ^ 2 := by
        have i := (τ r).summable_iff.2 sb
        have t := (τ r).tsum_eq (fun k => b k ^ 2)
        rw [← t]
        exact i.sum_le_tsum _ (fun _ _ => sq_nonneg _)
      linarith
    have K0 : 0 ≤ (∑' k, a k ^ 2 + ∑' k, b k ^ 2) / 2 := by
      have : 0 ≤ ∑' k, a k ^ 2 := tsum_nonneg fun k => sq_nonneg (a k)
      have : 0 ≤ ∑' k, b k ^ 2 := tsum_nonneg fun k => sq_nonneg (b k)
      linarith
    rw [h1]
    refine h2.trans ((Finset.sum_le_sum fun r _ => h3 r).trans ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sz.sum_le_tsum _ (fun k _ => z0 k)) K0
  exact ⟨summable_of_sum_le F0 fin, Real.tsum_le_of_sum_le F0 fin⟩

lemma summ_X (G : Good f) : Summable (X f) :=
  (three (amp_nn f) (amp_nn f) (amp_nn f) (summ_amp G) (summ_sq G) (summ_sq G) (Equiv.refl _)
    (fun _ => Equiv.refl _) (fun r => Equiv.subLeft r) (X f) (fun p => rfl)).1

lemma summ_term (G : Good f) : Summable (term f) :=
  Summable.of_norm_bounded (summ_X G) fun p => by rw [Real.norm_eq_abs]; exact term_le f p

lemma stretch_hasSum (G : Good f) : HasSum (term f) (stretching f) := by
  have s3 : Summable fun p => (2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * tri3 (vort f) f (vort f) p) :=
    Summable.of_norm_bounded (summ_X G) (norm_term f)
  have e : stretching f = ∑' p, term f p := by
    unfold stretching term
    rw [← Complex.re_tsum s3, tsum_mul_left, tsum_mul_left]
  rw [e]
  exact (summ_term G).hasSum

lemma vort_res (Q : Mode → Prop) [DecidablePred Q] (f : Field) : vort (res Q f) = res Q (vort f) := by
  funext k a
  by_cases h : Q k
  · fin_cases a <;> simp [res, vort, h]
  · fin_cases a <;> simp [res, vort, h]

lemma term_res (Q : Mode → Prop) [DecidablePred Q] (f : Field) (p : Mode × Mode) :
    term (res Q f) p = if Q p.1 ∧ Q p.2 ∧ Q (p.1 - p.2) then term f p else 0 := by
  have e : tri3 (vort (res Q f)) (res Q f) (vort (res Q f)) p
      = if Q p.1 ∧ Q p.2 ∧ Q (p.1 - p.2) then tri3 (vort f) f (vort f) p else 0 := by
    rw [vort_res]
    unfold tri3
    by_cases h1 : Q p.1
    · by_cases h2 : Q p.2
      · by_cases h3 : Q (p.1 - p.2)
        · simp [res, h1, h2, h3]
        · simp [res, h1, h2, h3]
      · simp [res, h1, h2]
    · simp [res, h1]
  unfold term
  rw [e]
  split_ifs <;> simp

def cls (p : Mode × Mode) : Option Plane :=
  if h : cross p.1 p.2 = 0 then none else some (mk (cross p.1 p.2) h)

lemma term_proj (f : Field) (c : Plane) (p : Mode × Mode) :
    term (proj c f) p = if cls p = some c then term f p else 0 := by
  by_cases h : cross p.1 p.2 = 0
  · have : cls p ≠ some c := by simp [cls, h]
    rw [if_neg this, term_collinear _ _ h]
  · have e : cls p = some c ↔ onP c p.1 ∧ onP c p.2 ∧ onP c (p.1 - p.2) := by
      have e1 : cls p = some c ↔ cross (rep c) (cross p.1 p.2) = 0 := by
        unfold cls
        rw [dif_neg h, Option.some_inj, eq_comm]
        exact eq_mk h
      rw [e1, bac]
      constructor
      · intro z
        have z' : ∀ i, dot (rep c) p.2 * p.1 i = dot (rep c) p.1 * p.2 i := fun i =>
          sub_eq_zero.1 (congrFun z i)
        have b0 : dot (rep c) p.2 = 0 := by
          by_contra nz
          apply h
          have : ∀ i, dot (rep c) p.2 * cross p.1 p.2 i = 0 := by
            intro i
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross0, cross1, cross2]
            · linear_combination (p.2 2) * z' 1 - (p.2 1) * z' 2
            · linear_combination (p.2 0) * z' 2 - (p.2 2) * z' 0
            · linear_combination (p.2 1) * z' 0 - (p.2 0) * z' 1
          funext i
          exact (mul_eq_zero.1 (this i)).resolve_left nz
        have a0 : dot (rep c) p.1 = 0 := by
          by_contra nz
          apply h
          have : ∀ i, dot (rep c) p.1 * cross p.1 p.2 i = 0 := by
            intro i
            fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross0, cross1, cross2]
            · linear_combination (p.1 2) * z' 1 - (p.1 1) * z' 2
            · linear_combination (p.1 0) * z' 2 - (p.1 2) * z' 0
            · linear_combination (p.1 1) * z' 0 - (p.1 0) * z' 1
          funext i
          exact (mul_eq_zero.1 (this i)).resolve_left nz
        exact ⟨a0, b0, onP_sub a0 b0⟩
      · rintro ⟨a, b, _⟩
        unfold onP at a b
        funext i
        rw [a, b]; simp
    unfold proj
    rw [term_res]
    exact if_congr e.symm rfl rfl

theorem plane_decomposition (G : Good f) :
    HasSum (fun c : Plane => stretching (proj c f)) (stretching f) := by
  have h := (stretch_hasSum G).tsum_fiberwise cls
  have z : ∀ x ∉ Set.range (some : Plane → Option Plane), (∑' p : cls ⁻¹' {x}, term f p) = 0 := by
    intro x hx
    cases x with
    | some c => exact absurd ⟨c, rfl⟩ hx
    | none =>
      have : ∀ p : cls ⁻¹' {(none : Option Plane)}, term f p = 0 := by
        rintro ⟨p, hp⟩
        refine term_collinear f p ?_
        by_contra bad
        simp [cls, bad] at hp
      simp [this]
  have h' := ((Option.some_injective Plane).hasSum_iff z).2 h
  refine h'.congr_fun fun c => ?_
  show stretching (proj c f) = ∑' p : cls ⁻¹' {some c}, term f p
  rw [tsum_subtype (cls ⁻¹' {some c}) (term f), ← (stretch_hasSum (good_proj G c)).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [term_proj, Set.indicator_apply]
  exact if_congr (by simp) rfl rfl

lemma exists_short (c : Plane) : ∃ m : ℕ, ∃ k, onP c k ∧ k ≠ 0 ∧ nsq k = m := by
  have d0 := rep_ne c
  obtain ⟨k, hk, k0⟩ : ∃ k, onP c k ∧ k ≠ 0 := by
    by_cases h : rep c 0 = 0 ∧ rep c 1 = 0
    · refine ⟨![1, 0, 0], ?_, ?_⟩
      · unfold onP; rw [dot3]; simp [h.1]
      · intro z
        have := congrFun z 0
        simp at this
    · refine ⟨![rep c 1, -rep c 0, 0], ?_, ?_⟩
      · unfold onP; rw [dot3]; simp; ring
      · intro z
        have a := congrFun z 0
        have b := congrFun z 1
        simp at a b
        exact h ⟨b, a⟩
  exact ⟨(nsq k).toNat, k, hk, k0, (Int.toNat_of_nonneg (nsq_nonneg k)).symm⟩

def eS (c : Plane) : Mode := Classical.choose (Nat.find_spec (exists_short c))

lemma eS_spec (c : Plane) : onP c (eS c) ∧ eS c ≠ 0 ∧ nsq (eS c) = (Nat.find (exists_short c) : ℤ) :=
  Classical.choose_spec (Nat.find_spec (exists_short c))

lemma eS_min (c : Plane) {k : Mode} (h : onP c k) (k0 : k ≠ 0) : nsq (eS c) ≤ nsq k := by
  have : Nat.find (exists_short c) ≤ (nsq k).toNat :=
    Nat.find_le ⟨k, h, k0, (Int.toNat_of_nonneg (nsq_nonneg k)).symm⟩
  have e := (eS_spec c).2.2
  have t := Int.toNat_of_nonneg (nsq_nonneg k)
  omega

lemma exists_off (c : Plane) : ∃ m : ℕ, ∃ k, onP c k ∧ cross (eS c) k ≠ 0 ∧ nsq k = m := by
  have se := eS_spec c
  obtain ⟨d, hd⟩ : ∃ d, d = rep c := ⟨_, rfl⟩
  have o : dot d (eS c) = 0 := by rw [hd]; exact se.1
  have k1 : onP c (cross d (eS c)) := by
    unfold onP; rw [← hd, dot3, cross0, cross1, cross2]; ring
  have k2 : cross (eS c) (cross d (eS c)) ≠ 0 := by
    rw [bac]
    have z : dot (eS c) d = 0 := by rw [← o, dot3, dot3]; ring
    have zz : dot (eS c) (eS c) = nsq (eS c) := by rw [dot3]; rfl
    intro bad
    apply rep_ne c
    funext i
    have := congrFun bad i
    simp only [z, zz, zero_mul, sub_zero, Pi.zero_apply] at this
    rw [← hd]
    exact (mul_eq_zero.1 this).resolve_left (nsq_pos se.2.1).ne'
  exact ⟨(nsq (cross d (eS c))).toNat, _, k1, k2, (Int.toNat_of_nonneg (nsq_nonneg _)).symm⟩

def gS (c : Plane) : Mode := Classical.choose (Nat.find_spec (exists_off c))

lemma gS_spec (c : Plane) : onP c (gS c) ∧ cross (eS c) (gS c) ≠ 0 ∧ nsq (gS c) = (Nat.find (exists_off c) : ℤ) :=
  Classical.choose_spec (Nat.find_spec (exists_off c))

lemma gS_min (c : Plane) {k : Mode} (h : onP c k) (k0 : cross (eS c) k ≠ 0) : nsq (gS c) ≤ nsq k := by
  have : Nat.find (exists_off c) ≤ (nsq k).toNat :=
    Nat.find_le ⟨k, h, k0, (Int.toNat_of_nonneg (nsq_nonneg k)).symm⟩
  have e := (gS_spec c).2.2
  have t := Int.toNat_of_nonneg (nsq_nonneg k)
  omega

lemma e_le_g (c : Plane) : nsq (eS c) ≤ nsq (gS c) := by
  refine eS_min c (gS_spec c).1 ?_
  intro z
  refine (gS_spec c).2.1 ?_
  rw [z]
  apply ext3 <;> simp only [cross0, cross1, cross2, Pi.zero_apply] <;> ring

def idot (a b : Mode) : ℤ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

lemma nsq_comb (a b : ℤ) (e g : Mode) : nsq (fun i => a * e i + b * g i)
    = a ^ 2 * nsq e + 2 * a * b * idot e g + b ^ 2 * nsq g := by
  unfold nsq idot; ring

lemma nsq_mul (a : ℤ) (k : Mode) : nsq (fun i => a * k i) = a ^ 2 * nsq k := by
  unfold nsq; ring

lemma red (c : Plane) : |2 * idot (eS c) (gS c)| ≤ nsq (eS c) := by
  have se := eS_spec c
  have sg := gS_spec c
  have key : ∀ s : ℤ, s = 1 ∨ s = -1 → nsq (gS c) ≤ nsq (fun i => s * eS c i + 1 * gS c i) := by
    intro s hs
    refine gS_min c ?_ ?_
    · have a := se.1
      have b := sg.1
      unfold onP at *
      rw [dot3] at *
      linear_combination s * a + b
    · have : cross (eS c) (fun i => s * eS c i + 1 * gS c i) = cross (eS c) (gS c) := by
        apply ext3 <;> simp only [cross0, cross1, cross2] <;> ring
      rw [this]; exact sg.2.1
  have p := key 1 (Or.inl rfl)
  have m := key (-1) (Or.inr rfl)
  rw [nsq_comb] at p m
  rw [abs_le]
  constructor <;> linarith

lemma basis (c : Plane) {k : Mode} (hk : onP c k) :
    ∃ m n : ℤ, ∀ i, k i = m * eS c i + n * gS c i := by
  have se := eS_spec c
  have sg := gS_spec c
  obtain ⟨e, he⟩ : ∃ e, e = eS c := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = gS c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = rep c := ⟨_, rfl⟩
  have oe : dot d e = 0 := by rw [hd, he]; exact se.1
  have og : dot d g = 0 := by rw [hd, hg]; exact sg.1
  have ok : dot d k = 0 := by rw [hd]; exact hk
  have det0 : idot k (cross e g) = 0 := by
    have key : ∀ j : Fin 3, d j * idot k (cross e g) = 0 := by
      intro j
      have id : d j * idot k (cross e g)
          = dot d e * cross g k j + dot d g * cross k e j + dot d k * cross e g j := by
        fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, idot, dot3, cross0, cross1, cross2]
          <;> ring
      rw [id, oe, og, ok]; ring
    obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
      rw [hd]; exact Function.ne_iff.1 (rep_ne c)
    exact (mul_eq_zero.1 (key j)).resolve_left hj
  obtain ⟨E, hE⟩ : ∃ E, E = nsq e := ⟨_, rfl⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ, Γ = nsq g := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = idot e g := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ⟩ : ∃ Δ, Δ = E * Γ - F ^ 2 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = idot k e * Γ - idot k g * F := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = idot k g * E - idot k e * F := ⟨_, rfl⟩
  have gram : ∀ i, Δ * k i = A * e i + B * g i := by
    intro i
    have id : Δ * k i = A * e i + B * g i + idot k (cross e g) * cross e g i := by
      rw [hΔ, hA, hB, hE, hΓ, hF]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, idot, nsq, cross0, cross1, cross2]
        <;> ring
    rw [id, det0, zero_mul, add_zero]
  have eg0 : cross e g ≠ 0 := by rw [he, hg]; exact sg.2.1
  have Δ0 : 0 < Δ := by
    have : Δ = nsq (cross e g) := by
      rw [hΔ, hE, hΓ, hF]
      simp only [nsq, idot, cross0, cross1, cross2]; ring
    rw [this]; exact nsq_pos eg0
  have E0 : 0 < E := by rw [hE, he]; exact nsq_pos se.2.1
  have EΓ : E ≤ Γ := by rw [hE, hΓ, he, hg]; exact e_le_g c
  have Γ0 : 0 < Γ := E0.trans_le EΓ
  have F2 : |2 * F| ≤ E := by rw [hF, hE, he, hg]; exact red c
  have round : ∀ A : ℤ, ∃ m : ℤ, |2 * (A - m * Δ)| ≤ Δ := by
    intro A
    refine ⟨(2 * A + Δ) / (2 * Δ), ?_⟩
    have h1 := Int.emod_add_mul_ediv (2 * A + Δ) (2 * Δ)
    have h2 := Int.emod_nonneg (2 * A + Δ) (show (2 * Δ) ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (2 * A + Δ) (show 0 < 2 * Δ by omega)
    obtain ⟨m, hm⟩ : ∃ m, m = (2 * A + Δ) / (2 * Δ) := ⟨_, rfl⟩
    rw [← hm] at h1 ⊢
    have e1 : 2 * (A - m * Δ) = (2 * A + Δ) % (2 * Δ) - Δ := by linear_combination -h1
    rw [e1, abs_le]
    constructor <;> omega
  obtain ⟨m, hm⟩ := round A
  obtain ⟨n, hn⟩ := round B
  obtain ⟨a, ha⟩ : ∃ a, a = A - m * Δ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = B - n * Δ := ⟨_, rfl⟩
  rw [← ha] at hm
  rw [← hb] at hn
  obtain ⟨k', hk'⟩ : ∃ k' : Mode, k' = fun i => k i - m * e i - n * g i := ⟨_, rfl⟩
  have comb : (fun i => Δ * k' i) = fun i => a * e i + b * g i := by
    funext i
    rw [hk', ha, hb]
    linear_combination gram i
  have ok' : onP c k' := by
    unfold onP
    rw [← hd, hk']
    simp only [dot3] at oe og ok ⊢
    linear_combination ok - m * oe - n * og
  have N : Δ ^ 2 * nsq k' = a ^ 2 * E + 2 * a * b * F + b ^ 2 * Γ := by
    have := congrArg nsq comb
    rw [nsq_mul, nsq_comb, ← hE, ← hΓ, ← hF] at this
    exact this
  have a2 : (2 * a) ^ 2 ≤ Δ ^ 2 := sq_le_sq' (abs_le.1 hm).1 (abs_le.1 hm).2
  have b2 : (2 * b) ^ 2 ≤ Δ ^ 2 := sq_le_sq' (abs_le.1 hn).1 (abs_le.1 hn).2
  have abF : (2 * a) * (2 * b) * (2 * F) ≤ Δ * Δ * E := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hm hn (abs_nonneg _) Δ0.le) F2 (abs_nonneg _) (mul_nonneg Δ0.le Δ0.le)
  have big : 4 * (Δ ^ 2 * nsq k') ≤ 3 * (Δ ^ 2 * Γ) := by
    rw [N]
    have t1 : (2 * a) ^ 2 * E ≤ Δ ^ 2 * E := mul_le_mul_of_nonneg_right a2 E0.le
    have t2 : (2 * b) ^ 2 * Γ ≤ Δ ^ 2 * Γ := mul_le_mul_of_nonneg_right b2 Γ0.le
    have t3 : Δ ^ 2 * E ≤ Δ ^ 2 * Γ := mul_le_mul_of_nonneg_left EΓ (sq_nonneg _)
    nlinarith
  have D2 : 0 < Δ ^ 2 := by positivity
  have small : nsq k' < Γ := by
    have : Δ ^ 2 * (4 * nsq k') ≤ Δ ^ 2 * (3 * Γ) := by linarith
    have := le_of_mul_le_mul_left this D2
    omega
  have line : cross e k' = 0 := by
    by_contra bad
    have := gS_min c ok' (by rw [← he]; exact bad)
    rw [← hg, ← hΓ] at this
    omega
  have b0 : b = 0 := by
    have l : cross e (fun i => Δ * k' i) = fun i => Δ * cross e k' i := by
      apply ext3 <;> simp only [cross0, cross1, cross2] <;> ring
    have r : cross e (fun i => a * e i + b * g i) = fun i => b * cross e g i := by
      apply ext3 <;> simp only [cross0, cross1, cross2] <;> ring
    rw [comb, r, line] at l
    by_contra bad
    apply eg0
    funext i
    have := congrFun l i
    simp only [Pi.zero_apply, mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left bad
  have k'0 : k' = 0 := by
    by_contra bad
    have le := eS_min c ok' bad
    rw [← he, ← hE] at le
    rw [b0] at N
    have a2E : (2 * a) ^ 2 * E ≤ Δ ^ 2 * E := mul_le_mul_of_nonneg_right a2 E0.le
    have : Δ ^ 2 * (4 * nsq k') ≤ Δ ^ 2 * E := by nlinarith
    have := le_of_mul_le_mul_left this D2
    omega
  refine ⟨m, n, fun i => ?_⟩
  have := congrFun k'0 i
  rw [hk', Pi.zero_apply] at this
  rw [← he, ← hg]; linarith

lemma tele (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (N : ℕ) :
    ∑ m ∈ Finset.range N, 1 / √(α + β * ((m:ℝ) + 1) ^ 2) ^ 3 ≤ 1 / (α * √β) := by
  have s0 : ∀ x : ℝ, 0 < α + β * x ^ 2 := fun x => by positivity
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun x => x / (α * √(α + β * x ^ 2)) := ⟨_, rfl⟩
  have dF' : ∀ x : ℝ, HasDerivAt F (1 / √(α + β * x ^ 2) ^ 3) x := by
    intro x
    have q : √(α + β * x ^ 2) ^ 2 = α + β * x ^ 2 := Real.sq_sqrt (s0 x).le
    have q0 : √(α + β * x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (s0 x)).ne'
    have d1 : HasDerivAt (fun x => α + β * x ^ 2) (β * (2 * x)) x := by
      have := ((hasDerivAt_pow 2 x).const_mul β).const_add α
      simpa using this
    have d2 := (d1.sqrt (s0 x).ne').const_mul α
    have d3 := (hasDerivAt_id x).div d2 (mul_ne_zero hα.ne' q0)
    rw [hF]
    refine d3.congr_deriv ?_
    have a0 := hα.ne'
    simp only [id]
    field_simp
    linear_combination q
  have step : ∀ m : ℕ, 1 / √(α + β * ((m:ℝ) + 1) ^ 2) ^ 3 ≤ F ((m + 1 : ℕ) : ℝ) - F (m : ℝ) := by
    intro m
    obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope F (fun x => 1 / √(α + β * x ^ 2) ^ 3)
      (show (m:ℝ) < (m:ℝ) + 1 by linarith)
      (fun x _ => (dF' x).continuousAt.continuousWithinAt) (fun x _ => dF' x)
    have e' : F ((m:ℝ) + 1) - F (m:ℝ) = 1 / √(α + β * ξ ^ 2) ^ 3 := by
      rw [e, add_sub_cancel_left, div_one]
    push_cast
    rw [e']
    have ξ0 : 0 ≤ ξ := (Nat.cast_nonneg m).trans hξ.1.le
    have le : α + β * ξ ^ 2 ≤ α + β * ((m:ℝ) + 1) ^ 2 := by
      have := pow_le_pow_left₀ ξ0 hξ.2.le 2
      have := mul_le_mul_of_nonneg_left this hβ.le
      linarith
    exact one_div_le_one_div_of_le (pow_pos (Real.sqrt_pos.2 (s0 ξ)) 3)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt le) 3)
  refine (Finset.sum_le_sum fun m _ => step m).trans ?_
  rw [Finset.sum_range_sub (fun m : ℕ => F (m:ℝ)) N]
  have F0 : F ((0:ℕ) : ℝ) = 0 := by rw [hF]; simp
  rw [F0, sub_zero, hF]
  have sb : 0 < √β := Real.sqrt_pos.2 hβ
  have sN : 0 < √(α + β * (N:ℝ) ^ 2) := Real.sqrt_pos.2 (s0 _)
  have le : (N:ℝ) * √β ≤ √(α + β * (N:ℝ) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt hβ.le, mul_comm]
    linarith
  show (N:ℝ) / (α * √(α + β * (N:ℝ) ^ 2)) ≤ 1 / (α * √β)
  rw [div_le_div_iff₀ (mul_pos hα sN) (mul_pos hα sb), one_mul]
  have := mul_le_mul_of_nonneg_left le hα.le
  linarith

lemma sym_sum (φ : ℤ → ℝ) (even : ∀ m, φ (-m) = φ m) (N : ℕ) :
    ∑ m ∈ Finset.Icc (-(N:ℤ)) N, φ m = φ 0 + 2 * ∑ m ∈ Finset.range N, φ ((m:ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Finset.Icc (-((N+1 : ℕ):ℤ)) ((N+1 : ℕ):ℤ)
        = insert (-((N:ℤ) + 1)) (insert ((N:ℤ) + 1) (Finset.Icc (-(N:ℤ)) N)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast; omega
    rw [e, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ, even]
    · ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

lemma sym_le (φ : ℤ → ℝ) (even : ∀ m, φ (-m) = φ m) (nn : ∀ m, 0 ≤ φ m) (s : Finset ℤ) (B : ℝ)
    (hB : ∀ N : ℕ, ∑ m ∈ Finset.range N, φ ((m:ℤ) + 1) ≤ B) : ∑ m ∈ s, φ m ≤ φ 0 + 2 * B := by
  have sub : s ⊆ Finset.Icc (-((s.sup Int.natAbs : ℕ):ℤ)) ((s.sup Int.natAbs : ℕ):ℤ) := by
    intro m hm
    have := Finset.le_sup (f := Int.natAbs) hm
    rw [Finset.mem_Icc]; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub fun m _ _ => nn m).trans ?_
  rw [sym_sum φ even]
  have := hB (s.sup Int.natAbs)
  linarith

lemma S1 (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (s : Finset ℤ) :
    ∑ m ∈ s, 1 / (α + β * (m:ℝ) ^ 2) ^ 2 ≤ 1 / α ^ 2 + 2 * ((1 / √α) * (1 / (α * √β))) := by
  have s0 : ∀ x : ℝ, 0 < α + β * x ^ 2 := fun x => by positivity
  have h := sym_le (fun m : ℤ => 1 / (α + β * (m:ℝ) ^ 2) ^ 2) (fun m => by simp)
    (fun m => by positivity) s ((1 / √α) * (1 / (α * √β))) (fun N => ?_)
  · simpa using h
  have pt : ∀ x : ℝ, 1 / (α + β * x ^ 2) ^ 2 ≤ (1 / √α) * (1 / √(α + β * x ^ 2) ^ 3) := by
    intro x
    have q : √(α + β * x ^ 2) ^ 2 = α + β * x ^ 2 := Real.sq_sqrt (s0 x).le
    have le : √α ≤ √(α + β * x ^ 2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg hβ.le (sq_nonneg x)))
    have qa : 0 < √α := Real.sqrt_pos.2 hα
    have qs : 0 < √(α + β * x ^ 2) := Real.sqrt_pos.2 (s0 x)
    have e : (α + β * x ^ 2) ^ 2 = √(α + β * x ^ 2) * √(α + β * x ^ 2) ^ 3 := by
      have : √(α + β * x ^ 2) * √(α + β * x ^ 2) ^ 3 = (√(α + β * x ^ 2) ^ 2) ^ 2 := by ring
      rw [this, q]
    rw [e, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (mul_pos qa (pow_pos qs 3))
      (mul_le_mul_of_nonneg_right le (pow_nonneg qs.le 3))
  refine (Finset.sum_le_sum fun m _ => ?_).trans (le_of_eq (Finset.mul_sum _ _ _).symm |>.trans
    (mul_le_mul_of_nonneg_left (tele α β hα hβ N) (by positivity)))
  have := pt ((m:ℝ) + 1)
  push_cast
  exact this

lemma S2 (α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (s : Finset ℤ) :
    ∑ n ∈ s, (if n = 0 then 0 else 1 / √(α + γ * (n:ℝ) ^ 2) ^ 3) ≤ 2 * (1 / (α * √γ)) := by
  have h := sym_le (fun n : ℤ => if n = 0 then 0 else 1 / √(α + γ * (n:ℝ) ^ 2) ^ 3)
    (fun n => by simp) (fun n => by positivity) s (1 / (α * √γ)) (fun N => ?_)
  · simpa using h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun m _ => ?_)) (tele α γ hα hγ N)
  have : ((m:ℤ) + 1) ≠ 0 := by omega
  rw [if_neg this]
  push_cast; rfl

lemma inv_range (N : ℕ) : ∑ m ∈ Finset.range N, 1 / ((m:ℝ) + 1) ^ 2 ≤ 2 - 2 / (2 * (N:ℝ) + 1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    have key : 1 / ((N:ℝ) + 1) ^ 2 ≤ 2 / (2 * (N:ℝ) + 1) - 2 / (2 * ((N+1 : ℕ):ℝ) + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma inv_sq_sum (s : Finset ℤ) : ∑ m ∈ s, (if m = 0 then 0 else 1 / (m:ℝ) ^ 2) ≤ 4 := by
  have h := sym_le (fun m : ℤ => if m = 0 then 0 else 1 / (m:ℝ) ^ 2)
    (fun m => by simp) (fun m => by positivity) s 2 (fun N => ?_)
  · simp at h ⊢; linarith
  have : ∑ m ∈ Finset.range N, (if ((m:ℤ) + 1) = 0 then 0 else 1 / ((((m:ℤ) + 1 : ℤ)) : ℝ) ^ 2)
      = ∑ m ∈ Finset.range N, 1 / ((m:ℝ) + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have : ((m:ℤ) + 1) ≠ 0 := by omega
    rw [if_neg this]
    push_cast; rfl
  rw [this]
  refine (inv_range N).trans ?_
  have : (0:ℝ) ≤ 2 / (2 * (N:ℝ) + 1) := by positivity
  linarith

lemma lattice_M (c : Plane) (μ : ℝ) (μ0 : 0 < μ) (hμ : 2 * π * √(nsq (gS c) : ℝ) ≤ μ) (F : Finset Mode)
    (hF : ∀ k ∈ F, onP c k ∧ cross (eS c) k ≠ 0) :
    ∑ k ∈ F, 1 / (μ ^ 2 + waveSq k) ^ 2
      ≤ 1 / (3 * μ ^ 2 * √(nsq (eS c) : ℝ) * √(nsq (gS c) : ℝ)) := by
  have se := eS_spec c
  have sg := gS_spec c
  have pi0 := Real.pi_pos
  have E0 : (0:ℝ) < (nsq (eS c) : ℝ) := by exact_mod_cast nsq_pos se.2.1
  have EG : (nsq (eS c) : ℝ) ≤ (nsq (gS c) : ℝ) := by exact_mod_cast e_le_g c
  have G0 : (0:ℝ) < (nsq (gS c) : ℝ) := E0.trans_le EG
  have rep2 : ∀ k : {k // k ∈ F}, ∃ q : ℤ × ℤ, ∀ i, k.1 i = q.1 * eS c i + q.2 * gS c i := by
    intro k
    obtain ⟨m, n, h⟩ := basis c (hF k.1 k.2).1
    exact ⟨(m, n), h⟩
  choose φ hφ using rep2
  have inj : Function.Injective φ := by
    intro a b h
    apply Subtype.ext
    funext i
    rw [hφ a i, hφ b i, h]
  have n0 : ∀ k : {k // k ∈ F}, (φ k).2 ≠ 0 := by
    intro k z
    refine (hF k.1 k.2).2 ?_
    have e : k.1 = fun i => (φ k).1 * eS c i := by
      funext i; rw [hφ k i, z]; ring
    rw [e]
    apply ext3 <;> simp only [cross0, cross1, cross2, Pi.zero_apply] <;> ring
  obtain ⟨β, hβ⟩ : ∃ β, β = 2 * π ^ 2 * (nsq (eS c) : ℝ) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 2 * π ^ 2 * (nsq (gS c) : ℝ) := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; positivity
  have γ0 : 0 < γ := by rw [hγ]; positivity
  obtain ⟨α, hα⟩ : ∃ α : ℤ → ℝ, α = fun n : ℤ => μ ^ 2 + γ * (n:ℝ) ^ 2 := ⟨_, rfl⟩
  have α0 : ∀ n, 0 < α n := fun n => by rw [hα]; positivity
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℤ × ℤ → ℝ, Φ = fun q =>
      if q.2 = 0 then 0 else 1 / (α q.2 + β * (q.1:ℝ) ^ 2) ^ 2 := ⟨_, rfl⟩
  have Φ0 : ∀ q, 0 ≤ Φ q := fun q => by rw [hΦ]; dsimp only; split_ifs <;> positivity
  have pt : ∀ k : {k // k ∈ F}, 1 / (μ ^ 2 + waveSq k.1) ^ 2 ≤ Φ (φ k) := by
    intro k
    have low : nsq (eS c) * (φ k).1 ^ 2 + nsq (gS c) * (φ k).2 ^ 2 ≤ 2 * nsq k.1 := by
      have e : k.1 = fun i => (φ k).1 * eS c i + (φ k).2 * gS c i := funext (hφ k)
      have N := congrArg nsq e
      rw [nsq_comb] at N
      have R := red c
      have EΓ := e_le_g c
      have E1 := (nsq_pos se.2.1).le
      obtain ⟨m, hm⟩ : ∃ m, m = (φ k).1 := ⟨_, rfl⟩
      obtain ⟨n, hn⟩ : ∃ n, n = (φ k).2 := ⟨_, rfl⟩
      rw [← hm, ← hn] at N ⊢
      have t : |2 * m * n * (2 * idot (eS c) (gS c))| ≤ (m ^ 2 + n ^ 2) * nsq (eS c) := by
        rw [abs_mul]
        refine mul_le_mul ?_ R (abs_nonneg _) (by positivity)
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (m - n), sq_nonneg (m + n)]
      have t' := (abs_le.1 t).1
      have u : n ^ 2 * nsq (eS c) ≤ n ^ 2 * nsq (gS c) := mul_le_mul_of_nonneg_left EΓ (sq_nonneg _)
      nlinarith
    have lowR : (nsq (eS c) : ℝ) * ((φ k).1 : ℝ) ^ 2 + (nsq (gS c) : ℝ) * ((φ k).2 : ℝ) ^ 2
        ≤ 2 * (nsq k.1 : ℝ) := by exact_mod_cast low
    have w : α (φ k).2 + β * ((φ k).1 : ℝ) ^ 2 ≤ μ ^ 2 + waveSq k.1 := by
      rw [hα]
      dsimp only
      unfold waveSq
      rw [modeSq_nsq, hβ, hγ]
      have := mul_le_mul_of_nonneg_left lowR (show 0 ≤ 2 * π ^ 2 by positivity)
      nlinarith
    rw [hΦ]
    dsimp only
    rw [if_neg (n0 k)]
    have p0 : 0 < α (φ k).2 + β * ((φ k).1 : ℝ) ^ 2 :=
      add_pos_of_pos_of_nonneg (α0 _) (mul_nonneg β0.le (sq_nonneg _))
    exact one_div_le_one_div_of_le (pow_pos p0 2) (pow_le_pow_left₀ p0.le w 2)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = F.attach.image φ := ⟨_, rfl⟩
  have h1 : ∑ k ∈ F, 1 / (μ ^ 2 + waveSq k) ^ 2 ≤ ∑ q ∈ Q, Φ q := by
    rw [← Finset.sum_attach F (fun k => 1 / (μ ^ 2 + waveSq k) ^ 2), hQ,
      Finset.sum_image (fun a _ b _ h => inj h)]
    exact Finset.sum_le_sum fun k _ => pt k
  have h2 : ∑ q ∈ Q, Φ q ≤ ∑ n ∈ Q.image Prod.snd, ∑ m ∈ Q.image Prod.fst, Φ (m, n) := by
    rw [Finset.sum_comm, ← Finset.sum_product' _ _ (fun m n => Φ (m, n))]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ => Φ0 _)
    exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hq, Finset.mem_image_of_mem _ hq⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 1 / μ + 2 / √β := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; positivity
  have h3 : ∀ n, ∑ m ∈ Q.image Prod.fst, Φ (m, n)
      ≤ K * (if n = 0 then 0 else 1 / √(μ ^ 2 + γ * (n:ℝ) ^ 2) ^ 3) := by
    intro n
    by_cases z : n = 0
    · rw [if_pos z, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun m _ => ?_)
      rw [hΦ]; simp [z]
    rw [if_neg z]
    have e : ∀ m : ℤ, Φ (m, n) = 1 / (α n + β * (m:ℝ) ^ 2) ^ 2 := fun m => by
      rw [hΦ]; simp [z]
    simp only [e]
    refine (S1 (α n) β (α0 n) β0 _).trans ?_
    have q : √(α n) ^ 2 = α n := Real.sq_sqrt (α0 n).le
    have q0 : 0 < √(α n) := Real.sqrt_pos.2 (α0 n)
    have qμ : μ ≤ √(α n) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hα]; exact le_add_of_nonneg_right (mul_nonneg γ0.le (sq_nonneg _))
    have an : α n = μ ^ 2 + γ * (n:ℝ) ^ 2 := by rw [hα]
    have sb : 0 < √β := Real.sqrt_pos.2 β0
    have t1 : 1 / α n ^ 2 ≤ (1 / μ) * (1 / √(α n) ^ 3) := by
      have ee : α n ^ 2 = √(α n) * √(α n) ^ 3 := by
        have : √(α n) * √(α n) ^ 3 = (√(α n) ^ 2) ^ 2 := by ring
        rw [this, q]
      rw [ee, one_div_mul_one_div]
      exact one_div_le_one_div_of_le (mul_pos μ0 (pow_pos q0 3))
        (mul_le_mul_of_nonneg_right qμ (pow_nonneg q0.le 3))
    have t2 : 2 * ((1 / √(α n)) * (1 / (α n * √β))) = (2 / √β) * (1 / √(α n) ^ 3) := by
      have : α n * √(α n) = √(α n) ^ 3 := by rw [pow_succ, q]
      rw [← this]
      field_simp
    rw [t2, ← an, hK, add_mul]
    exact add_le_add t1 le_rfl
  have h4 := Finset.sum_le_sum (s := Q.image Prod.snd) fun n _ => h3 n
  rw [← Finset.mul_sum] at h4
  have h5 := h4.trans (mul_le_mul_of_nonneg_left (S2 (μ ^ 2) γ (pow_pos μ0 2) γ0 _) K0)
  refine h1.trans (h2.trans (h5.trans ?_))
  obtain ⟨a, ha⟩ : ∃ a, a = √(nsq (eS c) : ℝ) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = √(nsq (gS c) : ℝ) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = √2 * π := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 E0
  have ab : a ≤ b := by rw [ha, hb]; exact Real.sqrt_le_sqrt EG
  have b0 : 0 < b := a0.trans_le ab
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have s2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have sβ : √β = κ * a := by
    have e : β = (κ * a) ^ 2 := by
      rw [hβ, hκ, ha, mul_pow, mul_pow, s2, Real.sq_sqrt E0.le]
    rw [e, Real.sqrt_sq (mul_nonneg κ0.le a0.le)]
  have sγ : √γ = κ * b := by
    have e : γ = (κ * b) ^ 2 := by
      rw [hγ, hκ, hb, mul_pow, mul_pow, s2, Real.sq_sqrt G0.le]
    rw [e, Real.sqrt_sq (mul_nonneg κ0.le b0.le)]
  rw [← ha, ← hb]
  rw [← hb] at hμ
  have e : K * (2 * (1 / (μ ^ 2 * √γ))) = (2 * a / (κ * μ) + 4 / κ ^ 2) * (1 / (μ ^ 2 * a * b)) := by
    rw [hK, sβ, sγ]
    have := a0.ne'
    have := b0.ne'
    have := κ0.ne'
    have := μ0.ne'
    field_simp
    ring
  rw [e]
  have κ1 : 4.4 ≤ κ := by
    have r : 1.41 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
    have p := Real.pi_gt_d2
    rw [hκ]
    nlinarith
  have t1 : 2 * a / (κ * μ) ≤ 0.08 := by
    rw [div_le_iff₀ (mul_pos κ0 μ0)]
    have p := Real.pi_gt_d2
    have m : 2 * π * a ≤ μ := (mul_le_mul_of_nonneg_left ab (by positivity)).trans hμ
    have m' : 6.28 * a ≤ μ := le_trans (mul_le_mul_of_nonneg_right (by linarith) a0.le) m
    have m'' : 4.4 * μ ≤ κ * μ := mul_le_mul_of_nonneg_right κ1 μ0.le
    nlinarith
  have t2 : 4 / κ ^ 2 ≤ 0.21 := by
    rw [div_le_iff₀ (pow_pos κ0 2)]
    have := pow_le_pow_left₀ (by norm_num) κ1 2
    nlinarith
  have third : 2 * a / (κ * μ) + 4 / κ ^ 2 ≤ 1 / 3 := by
    have : (0.08:ℝ) + 0.21 ≤ 1 / 3 := by norm_num
    linarith
  refine (mul_le_mul_of_nonneg_right third (by positivity)).trans (le_of_eq ?_)
  have := a0.ne'
  have := b0.ne'
  have := μ0.ne'
  field_simp

lemma schur (x w : Mode → ℝ) (w0 : ∀ k, 0 < w k) (M W G : ℝ)
    (hM : ∀ F : Finset Mode, (∀ k ∈ F, x k ≠ 0) → ∑ k ∈ F, 1 / (w k) ^ 2 ≤ M)
    (hW : ∀ F : Finset Mode, ∑ k ∈ F, w k * x k ^ 2 ≤ W)
    (hG : ∀ F : Finset Mode, ∑ k ∈ F, x k ^ 2 ≤ G) (Q R : Finset Mode) :
    ∑ q ∈ Q, ∑ r ∈ R, x (q + r) * x q * x r ≤ √M * √G * W := by
  have M0 : 0 ≤ M := by simpa using hM ∅ (by simp)
  have W0 : 0 ≤ W := by simpa using hW ∅
  obtain ⟨S, hS⟩ : ∃ S : Mode → ℝ, S = fun r => ∑ q ∈ Q, x q * x (q + r) := ⟨_, rfl⟩
  have e : ∑ q ∈ Q, ∑ r ∈ R, x (q + r) * x q * x r = ∑ r ∈ R, x r * S r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hS, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by ring
  have wx : ∀ k, 0 ≤ w k * x k ^ 2 := fun k => mul_nonneg (w0 k).le (sq_nonneg _)
  have one : ∀ r, S r ^ 2 ≤ M * ∑ q ∈ Q, (w q * x q ^ 2) * (w (q + r) * x (q + r) ^ 2) := by
    intro r
    obtain ⟨Qr, hQr⟩ : ∃ Qr, Qr = Q.filter (fun q => x q ≠ 0 ∧ x (q + r) ≠ 0) := ⟨_, rfl⟩
    have sub : Qr ⊆ Q := by rw [hQr]; exact Finset.filter_subset _ _
    have mem : ∀ q ∈ Qr, x q ≠ 0 ∧ x (q + r) ≠ 0 := fun q hq => by
      rw [hQr, Finset.mem_filter] at hq; exact hq.2
    have e1 : S r = ∑ q ∈ Qr, x q * x (q + r) := by
      rw [hS]
      refine (Finset.sum_subset sub fun q hq nq => ?_).symm
      rw [hQr, Finset.mem_filter] at nq
      by_cases a : x q = 0
      · rw [a, zero_mul]
      · by_cases b : x (q + r) = 0
        · rw [b, mul_zero]
        · exact absurd ⟨hq, a, b⟩ nq
    have CS := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Qr (r := fun q => x q * x (q + r))
      (f := fun q => 1 / (w q * w (q + r)))
      (g := fun q => (w q * x q ^ 2) * (w (q + r) * x (q + r) ^ 2))
      (fun q _ => (one_div_pos.2 (mul_pos (w0 _) (w0 _))).le)
      (fun q _ => mul_nonneg (wx _) (wx _))
      (fun q _ => by
        have a := (w0 q).ne'
        have b := (w0 (q + r)).ne'
        field_simp)
    have f1 : ∑ q ∈ Qr, 1 / (w q * w (q + r)) ≤ M := by
      have am : ∀ q, 1 / (w q * w (q + r)) ≤ (1 / (w q) ^ 2 + 1 / (w (q + r)) ^ 2) / 2 := by
        intro q
        have := sq_nonneg (1 / w q - 1 / w (q + r))
        have e2 : 1 / (w q * w (q + r)) = (1 / w q) * (1 / w (q + r)) := (one_div_mul_one_div _ _).symm
        rw [e2, ← one_div_pow, ← one_div_pow]
        nlinarith
      refine (Finset.sum_le_sum fun q _ => am q).trans ?_
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      have A := hM Qr fun q hq => (mem q hq).1
      have B : ∑ q ∈ Qr, 1 / (w (q + r)) ^ 2 ≤ M := by
        have h := hM (Qr.image fun q => q + r) (fun k hk => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hk
          exact (mem q hq).2)
        rwa [Finset.sum_image (fun a _ b _ h => add_right_cancel h)] at h
      linarith
    have f2 : ∑ q ∈ Qr, (w q * x q ^ 2) * (w (q + r) * x (q + r) ^ 2)
        ≤ ∑ q ∈ Q, (w q * x q ^ 2) * (w (q + r) * x (q + r) ^ 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub fun q _ _ => mul_nonneg (wx _) (wx _)
    rw [e1]
    exact CS.trans (mul_le_mul f1 f2 (Finset.sum_nonneg fun q _ => mul_nonneg (wx _) (wx _)) M0)
  have two : ∑ r ∈ R, S r ^ 2 ≤ M * W ^ 2 := by
    refine (Finset.sum_le_sum fun r _ => one r).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ M0
    rw [Finset.sum_comm]
    have : ∀ q, ∑ r ∈ R, (w q * x q ^ 2) * (w (q + r) * x (q + r) ^ 2) ≤ (w q * x q ^ 2) * W := by
      intro q
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (wx q)
      have h := hW (R.image fun r => q + r)
      rwa [Finset.sum_image (fun a _ b _ h => add_left_cancel h)] at h
    refine (Finset.sum_le_sum fun q _ => this q).trans ?_
    rw [← Finset.sum_mul, pow_two]
    exact mul_le_mul_of_nonneg_right (hW Q) W0
  rw [e]
  refine (Real.sum_mul_le_sqrt_mul_sqrt R x S).trans ?_
  have a : √(∑ r ∈ R, x r ^ 2) ≤ √G := Real.sqrt_le_sqrt (hG R)
  have b : √(∑ r ∈ R, S r ^ 2) ≤ √M * W := by
    refine (Real.sqrt_le_sqrt two).trans (le_of_eq ?_)
    rw [Real.sqrt_mul M0, Real.sqrt_sq W0]
  refine (mul_le_mul a b (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (le_of_eq (by ring))

end Jacobs.Geometry.Planes
