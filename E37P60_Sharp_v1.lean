import E37P60_Flow_v1

set_option linter.all false
set_option maxHeartbeats 3200000
set_option maxRecDepth 40000

open MeasureTheory Set Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic Jacobs.Geometry.Lady Jacobs.Geometry.Agmon Jacobs.Geometry.Fluct
open Jacobs.Geometry.Slab
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Planes

open _root_.Classical

theorem pencil_covers (v k : Mode) (v0 : v ≠ 0) : ∃ c : Plane, onP c v ∧ onP c k := by
  by_cases h : cross v k = 0
  · have d0 := exists_short
    obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := Function.ne_iff.1 v0
    obtain ⟨d, dn, dv⟩ : ∃ d : Mode, d ≠ 0 ∧ dot d v = 0 := by
      by_cases z : v 0 = 0 ∧ v 1 = 0
      · refine ⟨![1, 0, 0], fun q => ?_, ?_⟩
        · have := congrFun q 0; simp at this
        · rw [dot3]; simp [z.1]
      · refine ⟨![v 1, -v 0, 0], fun q => z ?_, ?_⟩
        · have a := congrFun q 0
          have b := congrFun q 1
          simp at a b
          exact ⟨b, a⟩
        · rw [dot3]; simp; ring
    refine ⟨mk d dn, (onP_mk dn).2 dv, (onP_mk dn).2 ?_⟩
    have r := fun i => par_rel h i j
    have e : v j * dot d k = k j * dot d v := by
      simp only [dot3]
      linear_combination (d 0) * (-(r 0)) + (d 1) * (-(r 1)) + (d 2) * (-(r 2))
    rw [dv, mul_zero] at e
    exact (mul_eq_zero.1 e).resolve_left hj
  · refine ⟨mk (cross v k) h, (onP_mk h).2 ?_, (onP_mk h).2 ?_⟩
    · simp only [dot3, cross0, cross1, cross2]; ring
    · simp only [dot3, cross0, cross1, cross2]; ring

section Triad

variable (k p : Mode)

def md (i : ℤ × ℤ) : Mode := fun t => i.1 * k t + i.2 * p t

def nu : Mode := cross k p

def wp : Mode := cross (nu k p) p

def amp6 (α b : ℝ) (c : ℂ) (i : ℤ × ℤ) : Fin 3 → ℂ :=
  if i = (0, 1) ∨ i = (0, -1) then fun t => (α:ℂ) * (wp k p t : ℂ)
  else if i = (1, 0) ∨ i = (-1, 0) then fun t => (b:ℂ) * (nu k p t : ℂ)
  else if i = (1, 1) then fun t => (b:ℂ) * c * (nu k p t : ℂ)
  else if i = (-1, -1) then fun t => (b:ℂ) * star c * (nu k p t : ℂ)
  else 0

def I6 : Finset (ℤ × ℤ) := {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}

def tri (α b : ℝ) (c : ℂ) : Field := fun m => ∑ i ∈ I6, if m = md k p i then amp6 k p α b c i else 0

variable {k p} {α b : ℝ} {c : ℂ}

lemma md_inj (ν0 : nu k p ≠ 0) : Function.Injective (md k p) := by
  intro i j h
  have key : ∀ x y : ℤ, md k p (x, y) = 0 → x = 0 ∧ y = 0 := by
    intro x y z
    have z0 := congrFun z 0
    have z1 := congrFun z 1
    have z2 := congrFun z 2
    simp only [md, Pi.zero_apply] at z0 z1 z2
    have a : ∀ t, x * nu k p t = 0 := by
      intro t
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nu, cross0, cross1, cross2]
      · linear_combination (p 2) * z1 - (p 1) * z2
      · linear_combination (p 0) * z2 - (p 2) * z0
      · linear_combination (p 1) * z0 - (p 0) * z1
    have bb : ∀ t, y * nu k p t = 0 := by
      intro t
      fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nu, cross0, cross1, cross2]
      · linear_combination (k 1) * z2 - (k 2) * z1
      · linear_combination (k 2) * z0 - (k 0) * z2
      · linear_combination (k 0) * z1 - (k 1) * z0
    obtain ⟨t, ht⟩ : ∃ t, nu k p t ≠ 0 := Function.ne_iff.1 ν0
    exact ⟨(mul_eq_zero.1 (a t)).resolve_right ht, (mul_eq_zero.1 (bb t)).resolve_right ht⟩
  have d : md k p (i.1 - j.1, i.2 - j.2) = 0 := by
    funext t
    have := congrFun h t
    simp only [md, Pi.zero_apply] at this ⊢
    linear_combination this
  obtain ⟨a, b'⟩ := key _ _ d
  exact Prod.ext (by omega) (by omega)

lemma amp_off {i : ℤ × ℤ} (h : i ∉ I6) : amp6 k p α b c i = 0 := by
  unfold I6 at h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  unfold amp6
  rw [if_neg (not_or.2 ⟨h3, h4⟩), if_neg (not_or.2 ⟨h1, h2⟩), if_neg h5, if_neg h6]

lemma tri_at (ν0 : nu k p ≠ 0) (j : ℤ × ℤ) : tri k p α b c (md k p j) = amp6 k p α b c j := by
  unfold tri
  simp only [(md_inj ν0).eq_iff]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · exact (amp_off h).symm

lemma tri_off {m : Mode} (h : m ∉ I6.image (md k p)) : tri k p α b c m = 0 := by
  unfold tri
  refine Finset.sum_eq_zero fun i hi => if_neg fun e => h ?_
  exact Finset.mem_image.2 ⟨i, hi, e.symm⟩

lemma md_neg (i : ℤ × ℤ) : md k p (-i) = -md k p i := by
  funext t; simp only [md, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply]; ring

lemma amp_neg (i : ℤ × ℤ) (t : Fin 3) : amp6 k p α b c (-i) t = star (amp6 k p α b c i t) := by
  by_cases h : i ∈ I6
  · unfold I6 at h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h <;> subst h <;> simp [amp6, Complex.conj_ofReal]
  · have h' : -i ∉ I6 := by
      intro q
      apply h
      unfold I6 at q ⊢
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at q ⊢
      omega
    rw [amp_off h, amp_off h']; simp

lemma dot_nu (i : ℤ × ℤ) : ∑ t, md k p i t * nu k p t = 0 := by
  simp only [Fin.sum_univ_three, md, nu, cross0, cross1, cross2]; ring

lemma dot_wp (n : ℤ) : ∑ t, md k p (0, n) t * wp k p t = 0 := by
  simp only [Fin.sum_univ_three, md, nu, wp, cross0, cross1, cross2]; ring

lemma div_amp (i : ℤ × ℤ) : ∑ t, (md k p i t : ℂ) * amp6 k p α b c i t = 0 := by
  have n : ∀ z : ℂ, ∑ t, (md k p i t : ℂ) * (z * (nu k p t : ℂ)) = 0 := by
    intro z
    have h : ∑ t, (md k p i t : ℂ) * (nu k p t : ℂ) = 0 := by exact_mod_cast dot_nu i
    calc ∑ t, (md k p i t : ℂ) * (z * (nu k p t : ℂ))
        = z * ∑ t, (md k p i t : ℂ) * (nu k p t : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [h, mul_zero]
  unfold amp6
  split_ifs with h1 h2 h3 h4
  · have w : ∑ t, (md k p i t : ℂ) * (wp k p t : ℂ) = 0 := by
      have : ∑ t, md k p i t * wp k p t = 0 := by
        rcases h1 with h | h <;> rw [h] <;> exact dot_wp _
      exact_mod_cast this
    calc ∑ t, (md k p i t : ℂ) * ((α:ℂ) * (wp k p t : ℂ))
        = (α:ℂ) * ∑ t, (md k p i t : ℂ) * (wp k p t : ℂ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = 0 := by rw [w, mul_zero]
  · exact n _
  · exact n _
  · exact n _
  · simp

lemma summ_fin (F : Mode → ℝ) (h : ∀ m ∉ I6.image (md k p), F m = 0) : Summable F :=
  summable_of_ne_finset_zero h

lemma good_tri (ν0 : nu k p ≠ 0) : Good (tri k p α b c) := by
  have off : ∀ m ∉ I6.image (md k p), tri k p α b c m = 0 := fun m h => tri_off h
  have zero : ∀ m ∉ I6.image (md k p), ∀ t, tri k p α b c m t = 0 := fun m h t => by
    rw [off m h]; rfl
  have mem : ∀ m ∈ I6.image (md k p), ∃ i, md k p i = m := fun m h => by
    obtain ⟨i, _, e⟩ := Finset.mem_image.1 h
    exact ⟨i, e⟩
  refine ⟨fun a => ?_, fun m => ?_, fun m t => ?_, ?_⟩
  · refine summ_fin (k := k) (p := p) _ fun m h => ?_
    simp [zero m h]
  · by_cases h : m ∈ I6.image (md k p)
    · obtain ⟨i, rfl⟩ := mem m h
      rw [tri_at ν0]; exact div_amp i
    · simp [zero m h]
  · by_cases h : m ∈ I6.image (md k p)
    · obtain ⟨i, rfl⟩ := mem m h
      rw [← md_neg, tri_at ν0, tri_at ν0]; exact amp_neg i t
    · have h' : -m ∉ I6.image (md k p) := by
        intro q
        obtain ⟨i, hi, e⟩ := Finset.mem_image.1 q
        apply h
        refine Finset.mem_image.2 ⟨-i, ?_, by rw [md_neg, e, neg_neg]⟩
        unfold I6 at hi ⊢
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg] at hi ⊢
        omega
      rw [zero m h, zero (-m) h']; simp
  · have e : (0 : Mode) = md k p (0, 0) := by funext t; simp [md]
    rw [e, tri_at ν0]
    exact amp_off (by unfold I6; decide)

lemma sum_I6 (F : ℤ × ℤ → ℝ) : ∑ i ∈ I6, F i
    = F (1, 0) + F (-1, 0) + F (0, 1) + F (0, -1) + F (1, 1) + F (-1, -1) := by
  unfold I6
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]; ring

lemma term_sum (ν0 : nu k p ≠ 0) : stretching (tri k p α b c)
    = ∑ i ∈ I6, ∑ j ∈ I6, term (tri k p α b c) (md k p i, md k p j) := by
  have G := good_tri (α := α) (b := b) (c := c) ν0
  rw [← (stretch_hasSum G).tsum_eq]
  have inj : Function.Injective fun q : (ℤ × ℤ) × (ℤ × ℤ) => (md k p q.1, md k p q.2) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (md_inj ν0 h.1) (md_inj ν0 h.2)
  have vz : ∀ m ∉ I6.image (md k p), vort (tri k p α b c) m = 0 := by
    intro m h
    funext a
    fin_cases a <;> simp [vort, tri_off h]
  rw [tsum_eq_sum (s := (I6 ×ˢ I6).image fun q => (md k p q.1, md k p q.2)), Finset.sum_image (fun a _ b _ h => inj h),
    Finset.sum_product]
  intro q hq
  have : q.1 ∉ I6.image (md k p) ∨ q.2 ∉ I6.image (md k p) := by
    by_contra bad
    rw [not_or, not_not, not_not] at bad
    obtain ⟨i, hi, e1⟩ := Finset.mem_image.1 bad.1
    obtain ⟨j, hj, e2⟩ := Finset.mem_image.1 bad.2
    exact hq (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, Prod.ext e1 e2⟩)
  unfold term tri3
  rcases this with h | h <;> simp [vz _ h]

lemma term_at (ν0 : nu k p ≠ 0) (i j : ℤ × ℤ) : term (tri k p α b c) (md k p i, md k p j)
    = ((2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * ∑ a, star (vort (tri k p α b c) (md k p i) a)
        * ((∑ t, vort (tri k p α b c) (md k p j) t * (md k p (i - j) t : ℂ))
          * amp6 k p α b c (i - j) a))).re := by
  have e : md k p i - md k p j = md k p (i - j) := by
    funext t; simp only [md, Pi.sub_apply, Prod.fst_sub, Prod.snd_sub]; ring
  unfold term tri3
  dsimp only
  rw [e, tri_at ν0 (i - j)]

variable (k p) in
def beta (b : ℝ) (c : ℂ) (i : ℤ × ℤ) : ℂ :=
  if i = (1, 1) then (b:ℂ) * c else if i = (-1, -1) then (b:ℂ) * star c else (b:ℂ)

variable (k p) in
def Tz (j r : ℤ × ℤ) : ℤ := ∑ t, cross (md k p j) (nu k p) t * md k p r t

variable (k p) in
def Xz (i : ℤ × ℤ) : ℤ := ∑ t, cross (md k p i) (nu k p) t * wp k p t

def normal (i : ℤ × ℤ) : Prop := i = (1, 0) ∨ i = (-1, 0) ∨ i = (1, 1) ∨ i = (-1, -1)

lemma amp_normal {i : ℤ × ℤ} (h : normal i) : amp6 k p α b c i = fun t => beta b c i * (nu k p t : ℂ) := by
  rcases h with h | h | h | h <;> subst h <;> simp [amp6, beta]

lemma amp_plane {s : ℤ} (h : s = 1 ∨ s = -1) : amp6 k p α b c (0, s) = fun t => (α:ℂ) * (wp k p t : ℂ) := by
  rcases h with h | h <;> subst h <;> simp [amp6]

lemma vort_at (ν0 : nu k p ≠ 0) (i : ℤ × ℤ) : vort (tri k p α b c) (md k p i)
    = ![Complex.I * ((md k p i 1 : ℂ) * amp6 k p α b c i 2 - (md k p i 2 : ℂ) * amp6 k p α b c i 1),
        Complex.I * ((md k p i 2 : ℂ) * amp6 k p α b c i 0 - (md k p i 0 : ℂ) * amp6 k p α b c i 2),
        Complex.I * ((md k p i 0 : ℂ) * amp6 k p α b c i 1 - (md k p i 1 : ℂ) * amp6 k p α b c i 0)] := by
  unfold vort
  rw [tri_at ν0 i]

lemma vort_normal (ν0 : nu k p ≠ 0) {i : ℤ × ℤ} (h : normal i) (t : Fin 3) :
    vort (tri k p α b c) (md k p i) t = Complex.I * beta b c i * (cross (md k p i) (nu k p) t : ℂ) := by
  rw [vort_at ν0, amp_normal h]
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, cross0, cross1, cross2] <;> push_cast <;> ring

lemma vort_plane (ν0 : nu k p ≠ 0) {s : ℤ} (h : s = 1 ∨ s = -1) (t : Fin 3) :
    vort (tri k p α b c) (md k p (0, s)) t = Complex.I * (α:ℂ) * (s:ℂ) * (nsq p : ℂ) * (nu k p t : ℂ) := by
  rw [vort_at ν0, amp_plane h]
  fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, md, wp, nu, nsq, cross0, cross1, cross2] <;>
    push_cast <;> ring

lemma term_form (ν0 : nu k p ≠ 0) (i j : ℤ × ℤ) : term (tri k p α b c) (md k p i, md k p j)
    = 8 * π ^ 3 * (Complex.I * ((∑ a, star (vort (tri k p α b c) (md k p i) a) * amp6 k p α b c (i - j) a)
        * (∑ t, vort (tri k p α b c) (md k p j) t * (md k p (i - j) t : ℂ)))).re := by
  rw [term_at ν0]
  have e : (∑ a, star (vort (tri k p α b c) (md k p i) a)
        * ((∑ t, vort (tri k p α b c) (md k p j) t * (md k p (i - j) t : ℂ)) * amp6 k p α b c (i - j) a))
      = (∑ a, star (vort (tri k p α b c) (md k p i) a) * amp6 k p α b c (i - j) a)
        * (∑ t, vort (tri k p α b c) (md k p j) t * (md k p (i - j) t : ℂ)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  have r : ((2 * π * Complex.I) * ((4 * π ^ 2 : ℝ) : ℂ)) = ((8 * π ^ 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [← mul_assoc, r, mul_assoc, Complex.re_ofReal_mul]

lemma term_off (ν0 : nu k p ≠ 0) {i j : ℤ × ℤ} (h : i - j ∉ I6) :
    term (tri k p α b c) (md k p i, md k p j) = 0 := by
  rw [term_form ν0, amp_off h]
  simp

lemma term_inplane (ν0 : nu k p ≠ 0) {s : ℤ} (h : s = 1 ∨ s = -1) (i : ℤ × ℤ) :
    term (tri k p α b c) (md k p i, md k p (0, s)) = 0 := by
  rw [term_form ν0]
  have z : (∑ t, vort (tri k p α b c) (md k p (0, s)) t * (md k p (i - (0, s)) t : ℂ)) = 0 := by
    have d : (∑ t, (nu k p t : ℂ) * (md k p (i - (0, s)) t : ℂ)) = 0 := by
      have h := dot_nu (k := k) (p := p) (i - (0, s))
      have h' : ∑ t, nu k p t * md k p (i - (0, s)) t = 0 := by
        exact (Finset.sum_congr rfl fun t _ => mul_comm _ _).trans h
      exact_mod_cast h'
    simp only [vort_plane ν0 h, mul_assoc]
    simp only [← Finset.mul_sum]
    rw [d]; simp
  rw [z]; simp

lemma dot_cast (x y : Mode) : (∑ t, (x t : ℂ) * (y t : ℂ)) = ((∑ t, x t * y t : ℤ) : ℂ) := by push_cast; rfl

lemma term_A (ν0 : nu k p ≠ 0) {s : ℤ} (hs : s = 1 ∨ s = -1) {j : ℤ × ℤ} (hj : normal j)
    (hr : normal ((0, s) - j)) : term (tri k p α b c) (md k p (0, s), md k p j)
      = 8 * π ^ 3 * α * s * (nsq p : ℝ) * (nsq (nu k p) : ℝ) * (Tz k p j ((0, s) - j) : ℝ)
        * (Complex.I * (beta b c ((0, s) - j) * beta b c j)).re := by
  have one : (∑ a, star (vort (tri k p α b c) (md k p (0, s)) a) * amp6 k p α b c ((0, s) - j) a)
      = -(Complex.I * (α:ℂ) * (s:ℂ) * (nsq p : ℂ)) * beta b c ((0, s) - j) * (nsq (nu k p) : ℂ) := by
    rw [amp_normal hr]
    have v : ∀ a, star (vort (tri k p α b c) (md k p (0, s)) a)
        = -(Complex.I * (α:ℂ) * (s:ℂ) * (nsq p : ℂ)) * (nu k p a : ℂ) := by
      intro a
      rw [vort_plane ν0 hs]
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      ring
    simp only [v, Fin.sum_univ_three, nsq]
    push_cast; ring
  have two : (∑ t, vort (tri k p α b c) (md k p j) t * (md k p ((0, s) - j) t : ℂ))
      = Complex.I * beta b c j * (Tz k p j ((0, s) - j) : ℂ) := by
    simp only [vort_normal ν0 hj, Tz, Fin.sum_univ_three]
    push_cast; ring
  rw [term_form ν0, one, two]
  have e : Complex.I * (-(Complex.I * (α:ℂ) * (s:ℂ) * (nsq p : ℂ)) * beta b c ((0, s) - j) * (nsq (nu k p) : ℂ)
        * (Complex.I * beta b c j * (Tz k p j ((0, s) - j) : ℂ)))
      = ((α * s * (nsq p : ℝ) * (nsq (nu k p) : ℝ) * (Tz k p j ((0, s) - j) : ℝ) : ℝ) : ℂ)
        * (Complex.I * (beta b c ((0, s) - j) * beta b c j)) := by
    push_cast
    linear_combination (-(Complex.I * (α:ℂ) * (s:ℂ) * (nsq p : ℂ) * beta b c ((0, s) - j) * (nsq (nu k p) : ℂ)
      * beta b c j * (Tz k p j ((0, s) - j) : ℂ))) * Complex.I_mul_I
  rw [e, Complex.re_ofReal_mul]
  ring

lemma term_B (ν0 : nu k p ≠ 0) {s : ℤ} (hs : s = 1 ∨ s = -1) {i j : ℤ × ℤ} (hi : normal i) (hj : normal j)
    (e : i - j = (0, s)) : term (tri k p α b c) (md k p i, md k p j)
      = 8 * π ^ 3 * α * (Xz k p i : ℝ) * (Tz k p j (0, s) : ℝ) * (Complex.I * (star (beta b c i) * beta b c j)).re := by
  have one : (∑ a, star (vort (tri k p α b c) (md k p i) a) * amp6 k p α b c (0, s) a)
      = -Complex.I * star (beta b c i) * (α:ℂ) * (Xz k p i : ℂ) := by
    rw [amp_plane hs]
    have v : ∀ a, star (vort (tri k p α b c) (md k p i) a)
        = -Complex.I * star (beta b c i) * (cross (md k p i) (nu k p) a : ℂ) := by
      intro a
      rw [vort_normal ν0 hi]
      simp only [Complex.star_def, map_mul, Complex.conj_I, map_intCast]
    simp only [v, Xz, Fin.sum_univ_three]
    push_cast; ring
  have two : (∑ t, vort (tri k p α b c) (md k p j) t * (md k p (0, s) t : ℂ))
      = Complex.I * beta b c j * (Tz k p j (0, s) : ℂ) := by
    simp only [vort_normal ν0 hj, Tz, Fin.sum_univ_three]
    push_cast; ring
  rw [term_form ν0, e, one, two]
  have q : Complex.I * (-Complex.I * star (beta b c i) * (α:ℂ) * (Xz k p i : ℂ) * (Complex.I * beta b c j * (Tz k p j (0, s) : ℂ)))
      = ((α * (Xz k p i : ℝ) * (Tz k p j (0, s) : ℝ) : ℝ) : ℂ) * (Complex.I * (star (beta b c i) * beta b c j)) := by
    push_cast
    linear_combination (-(Complex.I * star (beta b c i) * (α:ℂ) * (Xz k p i : ℂ) * beta b c j * (Tz k p j (0, s) : ℂ))) * Complex.I_mul_I
  rw [q, Complex.re_ofReal_mul]
  ring

lemma two_of (ν0 : nu k p ≠ 0) (j x y : ℤ × ℤ) (xy : x ≠ y) (hx : x ∈ I6) (hy : y ∈ I6)
    (h : ∀ i ∈ I6, i ≠ x → i ≠ y → i - j ∉ I6) :
    ∑ i ∈ I6, term (tri k p α b c) (md k p i, md k p j)
      = term (tri k p α b c) (md k p x, md k p j) + term (tri k p α b c) (md k p y, md k p j) := by
  rw [← Finset.sum_pair (f := fun i => term (tri k p α b c) (md k p i, md k p j)) xy]
  symm
  refine Finset.sum_subset (fun i hi => ?_) (fun i hi ni => term_off ν0 ?_)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with q | q <;> subst q <;> assumption
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ni
    exact h i hi ni.1 ni.2

theorem triad_formula (ν0 : nu k p ≠ 0) :
    stretching (tri k p α b c) = 16 * π ^ 3 * α * b ^ 2 * (nsq (nu k p) : ℝ) ^ 2
      * ((nsq (md k p (1, 1)) : ℝ) - (nsq k : ℝ)) * c.im := by
  rw [term_sum ν0, Finset.sum_comm, sum_I6]
  have z1 : ∑ i ∈ I6, term (tri k p α b c) (md k p i, md k p (0, 1)) = 0 :=
    Finset.sum_eq_zero fun i _ => term_inplane ν0 (Or.inl rfl) i
  have z2 : ∑ i ∈ I6, term (tri k p α b c) (md k p i, md k p (0, -1)) = 0 :=
    Finset.sum_eq_zero fun i _ => term_inplane ν0 (Or.inr rfl) i
  have n1 : normal (1, 0) := Or.inl rfl
  have n2 : normal (-1, 0) := Or.inr (Or.inl rfl)
  have n3 : normal (1, 1) := Or.inr (Or.inr (Or.inl rfl))
  have n4 : normal (-1, -1) := Or.inr (Or.inr (Or.inr rfl))
  rw [z1, z2,
    two_of ν0 (1, 0) (1, 1) (0, -1) (by decide) (by decide) (by decide) (by decide),
    two_of ν0 (-1, 0) (0, 1) (-1, -1) (by decide) (by decide) (by decide) (by decide),
    two_of ν0 (1, 1) (0, 1) (1, 0) (by decide) (by decide) (by decide) (by decide),
    two_of ν0 (-1, -1) (0, -1) (-1, 0) (by decide) (by decide) (by decide) (by decide)]
  rw [term_B ν0 (s := 1) (Or.inl rfl) n3 n1 (by decide),
    term_A ν0 (s := -1) (Or.inr rfl) n1 (by rw [show ((0:ℤ), (-1:ℤ)) - (1, 0) = (-1, -1) by decide]; exact n4),
    term_A ν0 (s := 1) (Or.inl rfl) n2 (by rw [show ((0:ℤ), (1:ℤ)) - (-1, 0) = (1, 1) by decide]; exact n3),
    term_B ν0 (s := -1) (Or.inr rfl) n4 n2 (by decide),
    term_A ν0 (s := 1) (Or.inl rfl) n3 (by rw [show ((0:ℤ), (1:ℤ)) - (1, 1) = (-1, 0) by decide]; exact n2),
    term_B ν0 (s := -1) (Or.inr rfl) n1 n3 (by decide),
    term_A ν0 (s := -1) (Or.inr rfl) n4 (by rw [show ((0:ℤ), (-1:ℤ)) - (-1, -1) = (1, 0) by decide]; exact n1),
    term_B ν0 (s := 1) (Or.inl rfl) n2 n4 (by decide)]
  rw [show ((0:ℤ), (-1:ℤ)) - (1, 0) = (-1, -1) by decide, show ((0:ℤ), (1:ℤ)) - (-1, 0) = (1, 1) by decide,
    show ((0:ℤ), (1:ℤ)) - (1, 1) = (-1, 0) by decide, show ((0:ℤ), (-1:ℤ)) - (-1, -1) = (1, 0) by decide]
  have b1 : beta b c (1, 0) = (b:ℂ) := by simp [beta]
  have b2 : beta b c (-1, 0) = (b:ℂ) := by simp [beta]
  have b3 : beta b c (1, 1) = (b:ℂ) * c := by simp [beta]
  have b4 : beta b c (-1, -1) = (b:ℂ) * star c := by simp [beta]
  simp only [b1, b2, b3, b4]
  have rA : (Complex.I * ((b:ℂ) * c * (b:ℂ))).re = -(b ^ 2 * c.im) := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  have rA' : (Complex.I * ((b:ℂ) * (b:ℂ) * c)).re = -(b ^ 2 * c.im) := by
    rw [show (b:ℂ) * (b:ℂ) * c = (b:ℂ) * c * (b:ℂ) by ring]; exact rA
  have rA2 : (Complex.I * ((b:ℂ) * ((b:ℂ) * c))).re = -(b ^ 2 * c.im) := by
    rw [show (b:ℂ) * ((b:ℂ) * c) = (b:ℂ) * c * (b:ℂ) by ring]; exact rA
  have rS : (Complex.I * ((b:ℂ) * star c * (b:ℂ))).re = b ^ 2 * c.im := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  have rS2 : (Complex.I * ((b:ℂ) * ((b:ℂ) * star c))).re = b ^ 2 * c.im := by
    rw [show (b:ℂ) * ((b:ℂ) * star c) = (b:ℂ) * star c * (b:ℂ) by ring]; exact rS
  have c1 : star ((b:ℂ) * c) * (b:ℂ) = (b:ℂ) * star c * (b:ℂ) := by
    simp [Complex.star_def]
  have c2 : star ((b:ℂ) * star c) * (b:ℂ) = (b:ℂ) * c * (b:ℂ) := by
    simp [Complex.star_def]
  have c3 : star (b:ℂ) * ((b:ℂ) * c) = (b:ℂ) * ((b:ℂ) * c) := by simp [Complex.star_def]
  have c4 : star (b:ℂ) * ((b:ℂ) * star c) = (b:ℂ) * ((b:ℂ) * star c) := by simp [Complex.star_def]
  rw [c1, c2, c3, c4]
  rw [show (b:ℂ) * ((b:ℂ) * c) = (b:ℂ) * ((b:ℂ) * c) from rfl]
  simp only [rA, rA2, rS, rS2]
  have key : (Xz k p (1, 1) : ℝ) * (Tz k p (1, 0) (0, 1) : ℝ) * (b ^ 2 * c.im)
      + -1 * (nsq p : ℝ) * (nsq (nu k p) : ℝ) * (Tz k p (1, 0) (-1, -1) : ℝ) * (b ^ 2 * c.im) = 0 + 0 + (
      (Xz k p (1, 1) : ℝ) * (Tz k p (1, 0) (0, 1) : ℝ) * (b ^ 2 * c.im)
      + -1 * (nsq p : ℝ) * (nsq (nu k p) : ℝ) * (Tz k p (1, 0) (-1, -1) : ℝ) * (b ^ 2 * c.im)) := by ring
  have T1 : Tz k p (-1, 0) (1, 1) = -Tz k p (1, 1) (-1, 0) := by
    simp only [Tz, Fin.sum_univ_three, md, nu, cross0, cross1, cross2]; ring
  have T2 : Tz k p (-1, -1) (1, 0) = -Tz k p (1, 0) (-1, -1) := by
    simp only [Tz, Fin.sum_univ_three, md, nu, cross0, cross1, cross2]; ring
  have main : (Xz k p (1, 1) : ℤ) * Tz k p (1, 0) (0, 1) - Xz k p (-1, -1) * Tz k p (-1, 0) (0, -1)
        - Xz k p (1, 0) * Tz k p (1, 1) (0, -1) + Xz k p (-1, 0) * Tz k p (-1, -1) (0, 1)
      = 2 * nsq (nu k p) ^ 2 * (nsq (md k p (1, 1)) - nsq k) := by
    simp only [Xz, Tz, Fin.sum_univ_three, md, nu, wp, nsq, cross0, cross1, cross2]; ring
  have mainR := congrArg (fun z : ℤ => (z : ℝ)) main
  push_cast at mainR
  rw [T1, T2]
  push_cast
  linear_combination (8 * π ^ 3 * α * b ^ 2 * c.im) * mainR

end Triad

def kM (M : ℕ) : Mode := ![(M:ℤ), 1, 0]
def pM (M : ℕ) : Mode := ![0, (M:ℤ), 1]

lemma nuM (M : ℕ) : nu (kM M) (pM M) = ![1, -(M:ℤ), (M:ℤ) ^ 2] := by
  apply ext3 <;> simp [nu, kM, pM, cross0, cross1, cross2] <;> ring

lemma nuM_ne (M : ℕ) : nu (kM M) (pM M) ≠ 0 := by
  intro h
  have := congrFun h 0
  rw [nuM] at this
  simp at this

lemma thin (M N : ℕ) (NM : N < M) : ¬ short N (mk (nu (kM M) (pM M)) (nuM_ne M)) := by
  intro s
  have se := eS_spec (mk (nu (kM M) (pM M)) (nuM_ne M))
  have o := (onP_mk (nuM_ne M)).1 se.1
  obtain ⟨x, hx⟩ : ∃ x, x = eS (mk (nu (kM M) (pM M)) (nuM_ne M)) := ⟨_, rfl⟩
  rw [← hx] at o
  have b : ∀ i, |x i| ≤ (N:ℤ) := fun i => by rw [hx]; exact s i
  rw [nuM, dot3] at o
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at o
  have NM' : (N:ℤ) < M := by exact_mod_cast NM
  have small : ∀ a : ℤ, |(M:ℤ) * a| ≤ N → a = 0 := by
    intro a h
    by_contra q
    have : (M:ℤ) * 1 ≤ (M:ℤ) * |a| := mul_le_mul_of_nonneg_left (abs_pos.2 q) (by positivity)
    rw [abs_mul, Nat.abs_cast] at h
    omega
  have e0 : x 0 = (M:ℤ) * (x 1 - M * x 2) := by linear_combination o
  have z1 : x 1 - M * x 2 = 0 := small _ (e0 ▸ b 0)
  have z2 : x 2 = 0 := by
    refine small _ ?_
    have : (M:ℤ) * x 2 = x 1 := by omega
    rw [this]; exact b 1
  have z3 : x 1 = 0 := by rw [z2] at z1; simpa using z1
  have z4 : x 0 = 0 := by rw [e0, z1, mul_zero]
  refine se.2.1 ?_
  rw [← hx]
  exact ext3 z4 z3 z2

lemma near_zero (M N : ℕ) (NM : N < M) (α b : ℝ) (c : ℂ) : near N (tri (kM M) (pM M) α b c) = 0 := by
  have ν0 := nuM_ne M
  have G := good_tri (α := α) (b := b) (c := c) ν0
  rw [near_eq G]
  refine (tsum_congr fun q => ?_).trans tsum_zero
  split_ifs with h
  swap
  · rfl
  obtain ⟨d, hd, sd⟩ := h
  by_contra bad
  have off : ∀ m, (¬ ∃ i, md (kM M) (pM M) i = m) → tri (kM M) (pM M) α b c m = 0 := by
    intro m h
    refine tri_off fun q => h ?_
    obtain ⟨i, _, e⟩ := Finset.mem_image.1 q
    exact ⟨i, e⟩
  have q1 : ∃ i, md (kM M) (pM M) i = q.1 := by
    by_contra h
    apply bad
    have v : vort (tri (kM M) (pM M) α b c) q.1 = 0 := by
      funext a; fin_cases a <;> simp [vort, off _ h]
    unfold term tri3; simp [v]
  have q2 : ∃ i, md (kM M) (pM M) i = q.2 := by
    by_contra h
    apply bad
    have v : vort (tri (kM M) (pM M) α b c) q.2 = 0 := by
      funext a; fin_cases a <;> simp [vort, off _ h]
    unfold term tri3; simp [v]
  obtain ⟨i, hi⟩ := q1
  obtain ⟨j, hj⟩ := q2
  have nc : cross q.1 q.2 ≠ 0 := fun z => bad (term_collinear _ _ z)
  have par : cross (cross q.1 q.2) (nu (kM M) (pM M)) = 0 := by
    have e : cross q.1 q.2 = fun t => (i.1 * j.2 - i.2 * j.1) * nu (kM M) (pM M) t := by
      rw [← hi, ← hj]
      apply ext3 <;> simp only [md, nu, cross0, cross1, cross2] <;> ring
    rw [e]
    apply ext3 <;> simp only [cross0, cross1, cross2, Pi.zero_apply] <;> ring
  have : d = mk (nu (kM M) (pM M)) ν0 := by
    unfold cls at hd
    rw [dif_neg nc, Option.some_inj] at hd
    rw [← hd]
    exact (mk_eq nc ν0).2 par
  rw [this] at sd
  exact thin M N NM sd

lemma sizes (M : ℕ) (α b : ℝ) (c : ℂ) (hc : ‖c‖ = 1) :
    gradSq (tri (kM M) (pM M) α b c) = 8 * π ^ 2 * (nsq (nu (kM M) (pM M)) : ℝ)
        * (α ^ 2 * ((M:ℝ) ^ 2 + 1) ^ 2 + b ^ 2 * ((M:ℝ) ^ 2 + 1) + b ^ 2 * (2 * (M:ℝ) ^ 2 + 2 * M + 2))
    ∧ lapSq (tri (kM M) (pM M) α b c) = 32 * π ^ 4 * (nsq (nu (kM M) (pM M)) : ℝ)
        * (α ^ 2 * ((M:ℝ) ^ 2 + 1) ^ 3 + b ^ 2 * ((M:ℝ) ^ 2 + 1) ^ 2
            + b ^ 2 * (2 * (M:ℝ) ^ 2 + 2 * M + 2) ^ 2) := by
  have ν0 := nuM_ne M
  have off : ∀ m ∉ I6.image (md (kM M) (pM M)), modeE (tri (kM M) (pM M) α b c) m = 0 := by
    intro m h
    unfold modeE; rw [tri_off h]; simp
  have fin : ∀ w : Mode → ℝ, ∑' m, w m * modeE (tri (kM M) (pM M) α b c) m
      = ∑ i ∈ I6, w (md (kM M) (pM M) i) * modeE (tri (kM M) (pM M) α b c) (md (kM M) (pM M) i) := by
    intro w
    rw [tsum_eq_sum (s := I6.image (md (kM M) (pM M))) (fun m h => by rw [off m h, mul_zero]),
      Finset.sum_image (fun a _ b _ h => md_inj ν0 h)]
  have c2 : c.re * c.re + c.im * c.im = 1 := by
    have h := Complex.sq_norm c
    rw [hc, one_pow, Complex.normSq_apply] at h
    exact h.symm
  have E : ∀ i ∈ I6, modeE (tri (kM M) (pM M) α b c) (md (kM M) (pM M) i)
      = if i = (0, 1) ∨ i = (0, -1) then α ^ 2 * (nsq (nu (kM M) (pM M)) : ℝ) * ((M:ℝ) ^ 2 + 1)
        else b ^ 2 * (nsq (nu (kM M) (pM M)) : ℝ) := by
    intro i hi
    unfold modeE
    rw [tri_at ν0]
    unfold I6 at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h | h | h | h | h <;> subst h <;>
      simp only [amp6, wp, nuM] <;> simp only [Fin.sum_univ_three, Prod.mk.injEq, Int.reduceEq, Int.reduceNeg, false_and,
        and_false, or_false, false_or, and_self, or_self, if_true, if_false, cross0, cross1, cross2, pM, nsq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
        norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_intCast, norm_star, hc,
        one_pow, mul_one] <;>
      push_cast <;> ring
  have W : ∀ i, modeSq (md (kM M) (pM M) i) = (i.1:ℝ) ^ 2 * ((M:ℝ) ^ 2 + 1) + (i.2:ℝ) ^ 2 * ((M:ℝ) ^ 2 + 1)
      + 2 * (i.1:ℝ) * (i.2:ℝ) * M := by
    intro i
    unfold modeSq md kM pM
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    push_cast; ring
  constructor
  · unfold gradSq
    rw [fin, sum_I6, E _ (by decide), E _ (by decide), E _ (by decide), E _ (by decide), E _ (by decide),
      E _ (by decide)]
    simp only [waveSq, W, Prod.mk.injEq, Int.reduceEq, Int.reduceNeg, false_and, and_false, or_false,
      false_or, and_self, or_self, if_true, if_false]
    push_cast; ring
  · unfold lapSq
    rw [fin (fun m => waveSq m ^ 2), sum_I6, E _ (by decide), E _ (by decide), E _ (by decide),
      E _ (by decide), E _ (by decide), E _ (by decide)]
    simp only [waveSq, W, Prod.mk.injEq, Int.reduceEq, Int.reduceNeg, false_and, and_false, or_false,
      false_or, and_self, or_self, if_true, if_false]
    push_cast; ring

theorem complexity_no_cost (N : ℕ) (C : ℝ) (C0 : 0 ≤ C) :
    ∃ M : ℕ, N < M ∧ ∃ f : Field, Good f ∧ near N f = 0 ∧ far N f = stretching f
      ∧ 0 < lapSq f ∧ C * lapSq f < stretching f
      ∧ gradSq f * √(lapSq f) ≤ 756 * (M:ℝ) * stretching f := by
  obtain ⟨M, hM⟩ : ∃ M, M = N + 1 := ⟨_, rfl⟩
  have M1 : (1:ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have M0 : (0:ℝ) < M := by linarith
  have pi0 := Real.pi_pos
  have pi4 := Real.pi_lt_d2
  have ν0 := nuM_ne M
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 400 * (C + 1) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; linarith
  obtain ⟨f, hf⟩ : ∃ f, f = tri (kM M) (pM M) A (A * M) Complex.I := ⟨_, rfl⟩
  have G : Good f := by rw [hf]; exact good_tri ν0
  have nz : near N f = 0 := by rw [hf]; exact near_zero M N (by omega) _ _ _
  have hI : ‖Complex.I‖ = 1 := by simp
  have sz := sizes M A (A * M) Complex.I hI
  rw [← hf] at sz
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (nsq (nu (kM M) (pM M)) : ℝ) := ⟨_, rfl⟩
  have nv : n = 1 + (M:ℝ) ^ 2 + (M:ℝ) ^ 4 := by
    rw [hn, nuM]
    unfold nsq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    push_cast; ring
  have S : stretching f = 16 * π ^ 3 * A * (A * M) ^ 2 * n ^ 2 * ((M:ℝ) + 1) ^ 2 := by
    rw [hf, triad_formula ν0, ← hn]
    have q : (nsq (md (kM M) (pM M) (1, 1)) : ℝ) - (nsq (kM M) : ℝ) = ((M:ℝ) + 1) ^ 2 := by
      unfold nsq md kM pM
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      push_cast; ring
    rw [q, Complex.I_im, mul_one]
  rw [← hn] at sz
  have M2 : (1:ℝ) ≤ (M:ℝ) ^ 2 := by nlinarith
  have M4 : (M:ℝ) ^ 4 ≤ n := by rw [nv]; nlinarith
  have n0 : 0 < n := lt_of_lt_of_le (pow_pos M0 4) M4
  have e1 : (M:ℝ) ^ 2 + 1 ≤ 2 * (M:ℝ) ^ 2 := by linarith
  have e2 : 2 * (M:ℝ) ^ 2 + 2 * M + 2 ≤ 6 * (M:ℝ) ^ 2 := by nlinarith
  have a0 : 0 ≤ (M:ℝ) ^ 2 + 1 := by positivity
  have b0 : 0 ≤ 2 * (M:ℝ) ^ 2 + 2 * M + 2 := by positivity
  have g1 : gradSq f ≤ 96 * π ^ 2 * A ^ 2 * n * (M:ℝ) ^ 4 := by
    rw [sz.1]
    have t : A ^ 2 * ((M:ℝ) ^ 2 + 1) ^ 2 + (A * M) ^ 2 * ((M:ℝ) ^ 2 + 1)
        + (A * M) ^ 2 * (2 * (M:ℝ) ^ 2 + 2 * M + 2) ≤ 12 * A ^ 2 * (M:ℝ) ^ 4 := by
      have x := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 e1 2) (sq_nonneg A)
      have y := mul_le_mul_of_nonneg_left e1 (sq_nonneg (A * M))
      have z := mul_le_mul_of_nonneg_left e2 (sq_nonneg (A * M))
      have s : A ^ 2 * (2 * (M:ℝ) ^ 2) ^ 2 + (A * M) ^ 2 * (2 * (M:ℝ) ^ 2) + (A * M) ^ 2 * (6 * (M:ℝ) ^ 2)
          = 12 * A ^ 2 * (M:ℝ) ^ 4 := by ring
      linarith
    refine (mul_le_mul_of_nonneg_left t (by positivity)).trans (le_of_eq (by ring))
  have h1 : lapSq f ≤ 1536 * π ^ 4 * A ^ 2 * n * (M:ℝ) ^ 6 := by
    rw [sz.2]
    have t : A ^ 2 * ((M:ℝ) ^ 2 + 1) ^ 3 + (A * M) ^ 2 * ((M:ℝ) ^ 2 + 1) ^ 2
        + (A * M) ^ 2 * (2 * (M:ℝ) ^ 2 + 2 * M + 2) ^ 2 ≤ 48 * A ^ 2 * (M:ℝ) ^ 6 := by
      have x := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 e1 3) (sq_nonneg A)
      have y := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 e1 2) (sq_nonneg (A * M))
      have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b0 e2 2) (sq_nonneg (A * M))
      have s : A ^ 2 * (2 * (M:ℝ) ^ 2) ^ 3 + (A * M) ^ 2 * (2 * (M:ℝ) ^ 2) ^ 2
          + (A * M) ^ 2 * (6 * (M:ℝ) ^ 2) ^ 2 = 48 * A ^ 2 * (M:ℝ) ^ 6 := by ring
      linarith
    refine (mul_le_mul_of_nonneg_left t (by positivity)).trans (le_of_eq (by ring))
  have hpos : 0 < lapSq f := by
    rw [sz.2]
    have : 0 < A ^ 2 * ((M:ℝ) ^ 2 + 1) ^ 3 := by positivity
    refine mul_pos (mul_pos (by positivity) n0) ?_
    have x : 0 ≤ (A * M) ^ 2 * ((M:ℝ) ^ 2 + 1) ^ 2 := by positivity
    have y : 0 ≤ (A * M) ^ 2 * (2 * (M:ℝ) ^ 2 + 2 * M + 2) ^ 2 := by positivity
    linarith
  have Slow : 16 * π ^ 3 * A ^ 3 * n ^ 2 * (M:ℝ) ^ 4 ≤ stretching f := by
    rw [S]
    have t : (M:ℝ) ^ 2 ≤ ((M:ℝ) + 1) ^ 2 := pow_le_pow_left₀ M0.le (by linarith) 2
    have e : 16 * π ^ 3 * A ^ 3 * n ^ 2 * (M:ℝ) ^ 4
        = 16 * π ^ 3 * A * (A * M) ^ 2 * n ^ 2 * (M:ℝ) ^ 2 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left t (by positivity)
  refine ⟨M, by omega, f, G, nz, by unfold far; rw [nz, sub_zero], hpos, ?_, ?_⟩
  · have small : C * (1536 * π ^ 4 * A ^ 2 * n * (M:ℝ) ^ 6) < 16 * π ^ 3 * A ^ 3 * n ^ 2 * (M:ℝ) ^ 4 := by
      have key : C * (96 * π) * (M:ℝ) ^ 2 < A * n := by
        have h1 : C * (96 * π) < A := by
          have : C * (96 * π) ≤ C * 303 := mul_le_mul_of_nonneg_left (by linarith) C0
          rw [hA]; linarith
        have h2 : (M:ℝ) ^ 2 ≤ n := le_trans (by nlinarith [pow_nonneg M0.le 2]) M4
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (pow_pos M0 2)) (mul_le_mul_of_nonneg_left h2 A0.le)
      have f0 : 0 < 16 * π ^ 3 * A ^ 2 * n * (M:ℝ) ^ 4 := by
        have := pow_pos M0 4
        positivity
      have := mul_lt_mul_of_pos_left key f0
      calc C * (1536 * π ^ 4 * A ^ 2 * n * (M:ℝ) ^ 6)
          = 16 * π ^ 3 * A ^ 2 * n * (M:ℝ) ^ 4 * (C * (96 * π) * (M:ℝ) ^ 2) := by ring
        _ < 16 * π ^ 3 * A ^ 2 * n * (M:ℝ) ^ 4 * (A * n) := this
        _ = 16 * π ^ 3 * A ^ 3 * n ^ 2 * (M:ℝ) ^ 4 := by ring
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 C0) (lt_of_lt_of_le small Slow)
  · have sn : 0 ≤ √n := Real.sqrt_nonneg _
    have sq : √n ^ 2 = n := Real.sq_sqrt n0.le
    have rt : √(lapSq f) ≤ 40 * π ^ 2 * A * √n * (M:ℝ) ^ 3 := by
      have r0 : 0 ≤ 40 * π ^ 2 * A * √n * (M:ℝ) ^ 3 := by
        have := pow_pos M0 3
        positivity
      refine le_trans (Real.sqrt_le_sqrt (h1.trans ?_)) (le_of_eq (Real.sqrt_sq r0))
      have e : (40 * π ^ 2 * A * √n * (M:ℝ) ^ 3) ^ 2 = 1600 * π ^ 4 * A ^ 2 * n * (M:ℝ) ^ 6 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, sq]; ring
      rw [e]
      have : 0 ≤ π ^ 4 * A ^ 2 * n * (M:ℝ) ^ 6 := by
        have := pow_pos M0 6
        positivity
      nlinarith
    have m2 : (M:ℝ) ^ 2 ≤ √n := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [show ((M:ℝ) ^ 2) ^ 2 = (M:ℝ) ^ 4 by ring]; exact M4
    have g0 := grad_nn f
    have prod := mul_le_mul g1 rt (Real.sqrt_nonneg _) (le_trans g0 g1)
    have e1' : 96 * π ^ 2 * A ^ 2 * n * (M:ℝ) ^ 4 * (40 * π ^ 2 * A * √n * (M:ℝ) ^ 3)
        = (240 * π) * ((M:ℝ) * (16 * π ^ 3 * A ^ 3 * n * √n * (M:ℝ) ^ 4 * (M:ℝ) ^ 2)) := by ring
    have up : 16 * π ^ 3 * A ^ 3 * n * √n * (M:ℝ) ^ 4 * (M:ℝ) ^ 2 ≤ stretching f := by
      have c0 : 0 ≤ 16 * π ^ 3 * A ^ 3 * n * √n * (M:ℝ) ^ 4 := by
        have := pow_pos M0 4
        positivity
      refine (mul_le_mul_of_nonneg_left m2 c0).trans (le_trans (le_of_eq ?_) Slow)
      have e : 16 * π ^ 3 * A ^ 3 * n * √n * (M:ℝ) ^ 4 * √n
          = 16 * π ^ 3 * A ^ 3 * n * (√n ^ 2) * (M:ℝ) ^ 4 := by ring
      rw [e, sq]; ring
    have s0 : 0 ≤ stretching f := le_trans (by positivity) Slow
    have c240 : 240 * π ≤ 756 := by linarith
    refine prod.trans (e1'.le.trans ?_)
    have := mul_le_mul c240 (mul_le_mul_of_nonneg_left up M0.le)
      (by have := pow_pos M0 4; have := pow_pos M0 2; positivity) (by norm_num : (0:ℝ) ≤ 756)
    refine this.trans (le_of_eq (by ring))

end Jacobs.Geometry.Planes
