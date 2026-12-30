import E37P24_JacobsFlux_v2
import E37P26_Agmon_v2
import E37P26_Rate_v3

open Set MeasureTheory Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open OpenObligations.Torus.Fidelity OpenObligations.Torus.NC
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon
open scoped BigOperators Real Topology

namespace Jacobs.Geometry.HighSelf

noncomputable section

def lowF (Λ : ℝ) (f : Field) : Field := fun k => if waveSq k ≤ Λ ^ 2 then f k else 0

def highF (Λ : ℝ) (f : Field) : Field := fun k => if waveSq k ≤ Λ ^ 2 then 0 else f k

def em (f : Field) (k : Mode) : ℝ := Real.sqrt (modeE f k)
def rho (k : Mode) : ℝ := Real.sqrt (waveSq k)
def be (f : Field) (k : Mode) : ℝ := rho k * em f k
def dotm (k j : Mode) : ℝ := ∑ i, ((k i : ℤ) : ℝ) * ((j i : ℤ) : ℝ)

lemma em_nn (f : Field) (k : Mode) : 0 ≤ em f k := Real.sqrt_nonneg _
lemma rho_nn (k : Mode) : 0 ≤ rho k := Real.sqrt_nonneg _
lemma be_nn (f : Field) (k : Mode) : 0 ≤ be f k := mul_nonneg (rho_nn _) (em_nn _ _)
lemma em_sq (f : Field) (k : Mode) : em f k ^ 2 = modeE f k := Real.sq_sqrt (modeE_nn f k)
lemma rho_sq (k : Mode) : rho k ^ 2 = waveSq k := Real.sq_sqrt (OpenObligations.Torus.Energy.waveSq_nn k)
lemma be_sq (f : Field) (k : Mode) : be f k ^ 2 = waveSq k * modeE f k := by
  rw [be, mul_pow, rho_sq, em_sq]
lemma msq_nn (k : Mode) : 0 ≤ modeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rho_eq (k : Mode) : rho k = 2 * π * Real.sqrt (modeSq k) := by
  unfold rho waveSq
  rw [show 4 * π ^ 2 * modeSq k = (2 * π) ^ 2 * modeSq k by ring, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity)]

def vec (k : Mode) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun i => ((k i : ℤ) : ℝ)

lemma norm_vec (k : Mode) : ‖vec k‖ = Real.sqrt (modeSq k) := by
  rw [EuclideanSpace.norm_eq]
  simp [vec, modeSq, sq_abs]

lemma rho_add (j m : Mode) : rho (j + m) ≤ rho j + rho m := by
  rw [rho_eq, rho_eq, rho_eq, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← norm_vec, ← norm_vec, ← norm_vec, show vec (j + m) = vec j + vec m from by
    ext i; simp [vec]]
  exact norm_add_le _ _

lemma dot_le (k j : Mode) : 4 * π ^ 2 * |dotm k j| ≤ rho k * rho j := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ((k i : ℤ) : ℝ)) (fun i => ((j i : ℤ) : ℝ))
  have h' : |dotm k j| ≤ Real.sqrt (modeSq k * modeSq j) := Real.abs_le_sqrt h
  rw [Real.sqrt_mul (msq_nn k)] at h'
  rw [rho_eq, rho_eq]
  have := mul_le_mul_of_nonneg_left h' (by positivity : (0:ℝ) ≤ 4 * π ^ 2)
  refine this.trans (le_of_eq ?_)
  ring

lemma waveSq_neg' (k : Mode) : waveSq (-k) = waveSq k := by
  unfold waveSq modeSq; simp

lemma modeE_low (Λ : ℝ) (f : Field) (k : Mode) :
    modeE (lowF Λ f) k = if waveSq k ≤ Λ ^ 2 then modeE f k else 0 := by
  unfold modeE lowF; split_ifs <;> simp
lemma modeE_high (Λ : ℝ) (f : Field) (k : Mode) :
    modeE (highF Λ f) k = if waveSq k ≤ Λ ^ 2 then 0 else modeE f k := by
  unfold modeE highF; split_ifs <;> simp

lemma norm_low_le (Λ : ℝ) (f : Field) (k : Mode) (a : Fin 3) : ‖lowF Λ f k a‖ ≤ ‖f k a‖ := by
  unfold lowF; split_ifs <;> simp
lemma norm_high_le (Λ : ℝ) (f : Field) (k : Mode) (a : Fin 3) : ‖highF Λ f k a‖ ≤ ‖f k a‖ := by
  unfold highF; split_ifs <;> simp

lemma inHs_of_le {r : ℝ} {f g : Field} (h : InHs r f) (le : ∀ k a, ‖g k a‖ ≤ ‖f k a‖) : InHs r g := fun a =>
  Summable.of_nonneg_of_le (fun k => by positivity)
    (fun k => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le k a) 2) (sq_nonneg _)) (h a)

lemma inHs_low {r : ℝ} {f : Field} (h : InHs r f) (Λ : ℝ) : InHs r (lowF Λ f) := inHs_of_le h (norm_low_le Λ f)
lemma inHs_high {r : ℝ} {f : Field} (h : InHs r f) (Λ : ℝ) : InHs r (highF Λ f) := inHs_of_le h (norm_high_le Λ f)

lemma div_low {f : Field} (h : DivFree f) (Λ : ℝ) : DivFree (lowF Λ f) := fun k => by
  unfold lowF; split_ifs
  · exact h k
  · simp
lemma div_high {f : Field} (h : DivFree f) (Λ : ℝ) : DivFree (highF Λ f) := fun k => by
  unfold highF; split_ifs
  · simp
  · exact h k
lemma real_low {f : Field} (h : IsRealField f) (Λ : ℝ) : IsRealField (lowF Λ f) := fun k i => by
  unfold lowF; rw [waveSq_neg']; split_ifs
  · exact h k i
  · simp
lemma real_high {f : Field} (h : IsRealField f) (Λ : ℝ) : IsRealField (highF Λ f) := fun k i => by
  unfold highF; rw [waveSq_neg']; split_ifs
  · simp
  · exact h k i

lemma split_entry (Λ : ℝ) (f : Field) (k : Mode) (a : Fin 3) : f k a = lowF Λ f k a + highF Λ f k a := by
  unfold lowF highF; split_ifs <;> simp

def bnd (Λ : ℝ) : ℤ := ⌊|Λ| / (2 * π)⌋

def lowSet (Λ : ℝ) : Finset Mode :=
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-bnd Λ) (bnd Λ)).filter fun k => waveSq k ≤ Λ ^ 2

lemma mem_lowSet {Λ : ℝ} {k : Mode} : k ∈ lowSet Λ ↔ waveSq k ≤ Λ ^ 2 := by
  unfold lowSet
  rw [Finset.mem_filter, Fintype.mem_piFinset, and_iff_right_iff_imp]
  intro h i
  rw [Finset.mem_Icc]
  have π0 := Real.pi_pos
  have h1 : ((k i : ℤ) : ℝ) ^ 2 ≤ modeSq k :=
    Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : (|((k i : ℤ) : ℝ)| * (2 * π)) ^ 2 ≤ |Λ| ^ 2 := by
    rw [mul_pow, sq_abs, sq_abs]
    unfold waveSq at h
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 4 * π ^ 2)]
  have h3 : |((k i : ℤ) : ℝ)| ≤ |Λ| / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]
    exact (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg _) two_ne_zero).1 h2
  have h4 : |k i| ≤ bnd Λ := by
    unfold bnd; rw [Int.le_floor]; push_cast; exact h3
  exact abs_le.1 h4

lemma card_low (Λ : ℝ) : (((lowSet Λ).erase 0).card : ℝ) ≤ |Λ| ^ 3 / 9 := by
  have π0 := Real.pi_pos
  have n0 : 0 ≤ bnd Λ := Int.floor_nonneg.2 (by positivity)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, bnd Λ = (n : ℤ) := ⟨(bnd Λ).toNat, (Int.toNat_of_nonneg n0).symm⟩
  have sub : (lowSet Λ).erase 0 ⊆ (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-bnd Λ) (bnd Λ)).erase 0 :=
    Finset.erase_subset_erase _ (Finset.filter_subset _ _)
  have z : (0 : Mode) ∈ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-bnd Λ) (bnd Λ) := by
    rw [Fintype.mem_piFinset]; intro i; simp [n0]
  have ci : (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by rw [Int.card_Icc]; omega
  have c1 : (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-bnd Λ) (bnd Λ)).card = (2 * n + 1) ^ 3 := by
    rw [Fintype.card_piFinset, hn, Finset.prod_const, ci, Finset.card_univ, Fintype.card_fin]
  have c2 : ((lowSet Λ).erase 0).card ≤ 26 * n ^ 3 := by
    refine (Finset.card_le_card sub).trans ?_
    rw [Finset.card_erase_of_mem z, c1]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    have a : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right h (by norm_num)
    have b : n ≤ n ^ 3 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right h (by norm_num)
    have e : (2 * n + 1) ^ 3 = 8 * n ^ 3 + 12 * n ^ 2 + 6 * n + 1 := by ring
    omega
  have nf : (n : ℝ) ≤ |Λ| / (2 * π) := by
    have := Int.floor_le (|Λ| / (2 * π))
    rw [show ⌊|Λ| / (2 * π)⌋ = bnd Λ from rfl, hn] at this
    exact_mod_cast this
  have p3 : (29.25 : ℝ) ≤ π ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14) Real.pi_gt_d2.le 3
    norm_num at h ⊢; linarith
  have q : (n : ℝ) * (2 * π) ≤ |Λ| := (le_div_iff₀ (by positivity)).1 nf
  have q3 := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (n : ℝ) * (2 * π)) q 3
  have c3 : (((lowSet Λ).erase 0).card : ℝ) ≤ 26 * (n : ℝ) ^ 3 := by exact_mod_cast c2
  have n3 : (0:ℝ) ≤ (n : ℝ) ^ 3 := by positivity
  have k1 : 26 * 9 * (n : ℝ) ^ 3 ≤ ((n : ℝ) * (2 * π)) ^ 3 := by
    rw [mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right p3 n3]
  linarith

lemma norm_tsum_low2 {F : Mode × Mode → ℂ} (S : Finset Mode) (B : Mode → Mode → ℝ)
    (hz : ∀ k j, j ∉ S → F (k, j) = 0) (hB : ∀ j ∈ S, Summable (B j)) (h : ∀ k j, j ∈ S → ‖F (k, j)‖ ≤ B j k) :
    ‖∑' p, F p‖ ≤ ∑ j ∈ S, ∑' k, B j k := by
  have key : ∀ j ∈ S, HasSum (fun q : Mode × Mode => if q.1 = j then B j q.2 else 0) (∑' k, B j k) := by
    intro j hj
    refine (Function.Injective.hasSum_iff (g := fun k : Mode => ((j, k) : Mode × Mode))
      (fun a b h => (Prod.mk.inj h).2) ?_).1 ?_
    · rintro ⟨x, y⟩ hx
      have : x ≠ j := fun c => hx ⟨y, by rw [c]⟩
      simp [this]
    · simpa [Function.comp_def] using (hB j hj).hasSum
  have G := hasSum_sum key
  have bound : ∀ q : Mode × Mode, ‖F (q.2, q.1)‖ ≤ ∑ j ∈ S, if q.1 = j then B j q.2 else 0 := by
    intro q
    rw [Finset.sum_ite_eq S q.1 (fun j => B j q.2)]
    split_ifs with hq
    · exact h _ _ hq
    · rw [hz _ _ hq, norm_zero]
  rw [← (Equiv.prodComm Mode Mode).tsum_eq F]
  exact tsum_of_norm_bounded G bound

def shiftPair : Mode × Mode ≃ Mode × Mode where
  toFun q := (q.2 + q.1, q.2)
  invFun p := (p.1 - p.2, p.2)
  left_inv q := by simp
  right_inv p := by simp

lemma norm_tsum_low1 {F : Mode × Mode → ℂ} (S : Finset Mode) (B : Mode → Mode → ℝ)
    (hz : ∀ j m, m ∉ S → F (j + m, j) = 0) (hB : ∀ m ∈ S, Summable (B m))
    (h : ∀ j m, m ∈ S → ‖F (j + m, j)‖ ≤ B m j) :
    ‖∑' p, F p‖ ≤ ∑ m ∈ S, ∑' j, B m j := by
  have key : ∀ m ∈ S, HasSum (fun q : Mode × Mode => if q.1 = m then B m q.2 else 0) (∑' j, B m j) := by
    intro m hm
    refine (Function.Injective.hasSum_iff (g := fun j : Mode => ((m, j) : Mode × Mode))
      (fun a b h => (Prod.mk.inj h).2) ?_).1 ?_
    · rintro ⟨x, y⟩ hx
      have : x ≠ m := fun c => hx ⟨y, by rw [c]⟩
      simp [this]
    · simpa [Function.comp_def] using (hB m hm).hasSum
  have G := hasSum_sum key
  have bound : ∀ q : Mode × Mode, ‖F (shiftPair q)‖ ≤ ∑ m ∈ S, if q.1 = m then B m q.2 else 0 := by
    intro q
    rw [Finset.sum_ite_eq S q.1 (fun m => B m q.2)]
    split_ifs with hq
    · exact h _ _ hq
    · show ‖F (q.2 + q.1, q.2)‖ ≤ 0
      rw [hz _ _ hq, norm_zero]
  rw [← shiftPair.tsum_eq F]
  exact tsum_of_norm_bounded G bound

lemma tri3_le (a b c : Field) (k j : Mode) :
    ‖tri3 a b c (k, j)‖ ≤ em a j * Real.sqrt (modeSq (k - j)) * (em c k * em b (k - j)) := by
  have d : ‖∑ i, a j i * (((k - j) i : ℤ) : ℂ)‖ ≤ em a j * Real.sqrt (modeSq (k - j)) := by
    refine (norm_sum_le _ _).trans ?_
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖a j i‖) (fun i => |(((k - j) i : ℤ) : ℝ)|)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => by rw [norm_mul, Complex.norm_intCast])) (cs.trans (le_of_eq ?_))
    unfold em modeE modeSq
    simp only [sq_abs]
  have s : ‖tri3 a b c (k, j)‖ ≤ ‖∑ i, a j i * (((k - j) i : ℤ) : ℂ)‖ * (em c k * em b (k - j)) := by
    unfold tri3
    refine (norm_sum_le _ _).trans ?_
    have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖c k x‖) (fun x => ‖b (k - j) x‖)
    have e : ∀ x : Fin 3, ‖star (c k x) * ((∑ i, a j i * (((k - j) i : ℤ) : ℂ)) * b (k - j) x)‖
        = ‖∑ i, a j i * (((k - j) i : ℤ) : ℂ)‖ * (‖c k x‖ * ‖b (k - j) x‖) := fun x => by
      rw [norm_mul, norm_mul, norm_star]; ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left cs (norm_nonneg _)
  exact s.trans (mul_le_mul_of_nonneg_right d (mul_nonneg (em_nn _ _) (em_nn _ _)))

def term (a b c : Field) (p : Mode × Mode) : ℂ := (2 * π * Complex.I) * ((waveSq p.1 : ℂ) * tri3 a b c p)

def T (a b c : Field) : ℂ := ∑' p, term a b c p

lemma norm_two_pi_I : ‖(2 * π * Complex.I : ℂ)‖ = 2 * π := by
  rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

lemma term_le (a b c : Field) (k j : Mode) :
    ‖term a b c (k, j)‖ ≤ waveSq k * em c k * em a j * be b (k - j) := by
  unfold term
  rw [norm_mul, norm_two_pi_I, norm_mul, Complex.norm_real, Real.norm_of_nonneg (OpenObligations.Torus.Energy.waveSq_nn _)]
  have h := mul_le_mul_of_nonneg_left (tri3_le a b c k j)
    (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * π) (OpenObligations.Torus.Energy.waveSq_nn k))
  rw [← mul_assoc]
  refine h.trans (le_of_eq ?_)
  unfold be
  rw [rho_eq]
  ring

def lapF (f : Field) : Field := fun k a => (waveSq k : ℂ) * f k a

lemma inHs_lap {f : Field} (h : InHs 2 f) : InHs 0 (lapF f) := fun a => by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((h a : Summable fun k => weight 2 k ^ 2 * ‖f k a‖ ^ 2).mul_left (16 * π ^ 4))
  have m := msq_nn k
  unfold lapF
  rw [w0, one_pow, one_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (OpenObligations.Torus.Energy.waveSq_nn k), mul_pow, w2,
    ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold waveSq
  have : modeSq k ^ 2 ≤ (1 + modeSq k) ^ 2 := by nlinarith
  calc (4 * π ^ 2 * modeSq k) ^ 2 = 16 * π ^ 4 * modeSq k ^ 2 := by ring
    _ ≤ 16 * π ^ 4 * (1 + modeSq k) ^ 2 := mul_le_mul_of_nonneg_left this (by positivity)

lemma tri3_lap (a b c : Field) (p : Mode × Mode) : tri3 a b (lapF c) p = (waveSq p.1 : ℂ) * tri3 a b c p := by
  unfold tri3 lapF
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring

lemma term_summable {a b c : Field} (ha : InHs 2 a) (hb : InHs 2 b) (hc : InHs 2 c) : Summable (term a b c) := by
  have h : Summable (tri3 a b (lapF c)) :=
    tri3_summable (P_bound 2 (by norm_num) a ha).1 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hb) (inHs_lap hc)
  refine (h.mul_left (2 * π * Complex.I)).congr fun p => ?_
  rw [tri3_lap]; rfl

lemma sum_be_sq {f : Field} (h : InHs 2 f) : Summable (fun k => be f k ^ 2) ∧ ∑' k, be f k ^ 2 = gradSq f :=
  ⟨(summable_grad h).congr fun k => (be_sq f k).symm, tsum_congr fun k => be_sq f k⟩

lemma amgm {x y : Field} (hx : InHs 2 x) (hy : InHs 2 y) (m : Mode) :
    Summable (fun j => be x (j + m) * be y j) ∧ ∑' j, be x (j + m) * be y j ≤ (gradSq x + gradSq y) / 2 := by
  obtain ⟨sx, ex⟩ := sum_be_sq hx
  obtain ⟨sy, ey⟩ := sum_be_sq hy
  have sx' : Summable fun j => be x (j + m) ^ 2 := shift_summable sx m
  have s2 := (sx'.add sy).div_const 2
  have le : ∀ j, be x (j + m) * be y j ≤ (be x (j + m) ^ 2 + be y j ^ 2) / 2 := fun j => by
    have := two_mul_le_add_sq (be x (j + m)) (be y j); linarith
  have s1 : Summable fun j => be x (j + m) * be y j :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (be_nn _ _) (be_nn _ _)) le s2
  refine ⟨s1, (s1.tsum_le_tsum le s2).trans (le_of_eq ?_)⟩
  rw [tsum_div_const, sx'.tsum_add sy, shift_tsum (fun j => be x j ^ 2) m, ex, ey]

def A0 (Λ : ℝ) (f : Field) : ℝ := ∑ k ∈ lowSet Λ, em (lowF Λ f) k
def A1 (Λ : ℝ) (f : Field) : ℝ := ∑ k ∈ lowSet Λ, be (lowF Λ f) k

lemma A0_nn (Λ : ℝ) (f : Field) : 0 ≤ A0 Λ f := Finset.sum_nonneg fun _ _ => em_nn _ _
lemma A1_nn (Λ : ℝ) (f : Field) : 0 ≤ A1 Λ f := Finset.sum_nonneg fun _ _ => be_nn _ _

lemma low_zero {Λ : ℝ} {f : Field} {k : Mode} (h : k ∉ lowSet Λ) : lowF Λ f k = 0 := by
  unfold lowF; rw [if_neg]; exact fun c => h (mem_lowSet.2 c)

lemma em_zero_of {f : Field} {k : Mode} (h : f k = 0) : em f k = 0 := by
  unfold em modeE; simp [h]

lemma rho_le_of_low {Λ : ℝ} (hΛ : 0 ≤ Λ) {m : Mode} (h : m ∈ lowSet Λ) : rho m ≤ Λ := by
  unfold rho
  calc Real.sqrt (waveSq m) ≤ Real.sqrt (Λ ^ 2) := Real.sqrt_le_sqrt (mem_lowSet.1 h)
    _ = Λ := Real.sqrt_sq hΛ

lemma T_wvw {f : Field} (h : InHs 2 f) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ‖T (highF Λ f) (lowF Λ f) (highF Λ f)‖ ≤ 2 * A1 Λ f * gradSq (highF Λ f) := by
  set v := lowF Λ f with hv
  set w := highF Λ f with hw
  have hw2 : InHs 2 w := inHs_high h Λ
  have key := norm_tsum_low1 (F := term w v w) (lowSet Λ) (fun m j => be v m * (2 * (be w (j + m) * be w j)))
    (fun j m hm => by
      have z : v m = 0 := low_zero hm
      unfold term tri3
      simp [add_sub_cancel_left, z])
    (fun m _ => (((amgm hw2 hw2 m).1.mul_left 2).mul_left _))
    (fun j m hm => by
      refine (term_le w v w (j + m) j).trans ?_
      rw [add_sub_cancel_left]
      have r1 : rho m ≤ Λ := rho_le_of_low hΛ hm
      have r2 : (rho j + rho m) * em w j ≤ 2 * be w j := by
        by_cases c : waveSq j ≤ Λ ^ 2
        · have z : em w j = 0 := em_zero_of (if_pos c)
          simp [be, z]
        · have : Λ ≤ rho j := by
            unfold rho
            calc Λ = Real.sqrt (Λ ^ 2) := (Real.sqrt_sq hΛ).symm
              _ ≤ Real.sqrt (waveSq j) := Real.sqrt_le_sqrt (le_of_lt (not_le.1 c))
          unfold be
          nlinarith [mul_le_mul_of_nonneg_right (r1.trans this) (em_nn w j)]
      have r3 : waveSq (j + m) ≤ rho (j + m) * (rho j + rho m) := by
        rw [← rho_sq, sq]
        exact mul_le_mul_of_nonneg_left (rho_add j m) (rho_nn _)
      have e0 := em_nn w (j + m)
      have e1 := em_nn w j
      have b0 := be_nn v m
      calc waveSq (j + m) * em w (j + m) * em w j * be v m
          ≤ (rho (j + m) * (rho j + rho m)) * em w (j + m) * em w j * be v m := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r3 e0) e1) b0
        _ = be v m * (be w (j + m) * ((rho j + rho m) * em w j)) := by unfold be; ring
        _ ≤ be v m * (be w (j + m) * (2 * be w j)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r2 (be_nn _ _)) b0
        _ = be v m * (2 * (be w (j + m) * be w j)) := by ring)
  refine key.trans ?_
  have each : ∀ m ∈ lowSet Λ, ∑' j, be v m * (2 * (be w (j + m) * be w j)) ≤ be v m * (2 * gradSq w) := by
    intro m _
    rw [tsum_mul_left, tsum_mul_left]
    have := (amgm hw2 hw2 m).2
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by norm_num)) (be_nn _ _)
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]; unfold A1; rw [← hv]; ring

lemma T_vvw {f : Field} (h : InHs 2 f) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ‖T (lowF Λ f) (lowF Λ f) (highF Λ f)‖ ≤ Λ * A0 Λ f * (gradSq (lowF Λ f) + gradSq (highF Λ f)) := by
  set v := lowF Λ f with hv
  set w := highF Λ f with hw
  have hw2 : InHs 2 w := inHs_high h Λ
  have hv2 : InHs 2 v := inHs_low h Λ
  set B : Mode → Mode → ℝ := fun m j => if j ∈ lowSet Λ then 2 * Λ * em v j * (be w (j + m) * be v m) else 0 with hB
  have key := norm_tsum_low1 (F := term v v w) (lowSet Λ) B
    (fun j m hm => by
      have z : v m = 0 := low_zero hm
      unfold term tri3
      simp [add_sub_cancel_left, z])
    (fun m _ => summable_of_ne_finset_zero (s := lowSet Λ) fun j hj => by simp [hB, hj])
    (fun j m hm => by
      refine (term_le v v w (j + m) j).trans ?_
      rw [add_sub_cancel_left]
      by_cases c : j ∈ lowSet Λ
      · simp only [hB, if_pos c]
        have r1 : rho m ≤ Λ := rho_le_of_low hΛ hm
        have r2 : rho j ≤ Λ := rho_le_of_low hΛ c
        have r3 : waveSq (j + m) ≤ rho (j + m) * (2 * Λ) := by
          rw [← rho_sq, sq]
          exact mul_le_mul_of_nonneg_left ((rho_add j m).trans (by linarith)) (rho_nn _)
        have e0 := em_nn w (j + m)
        have e1 := em_nn v j
        have b0 := be_nn v m
        calc waveSq (j + m) * em w (j + m) * em v j * be v m
            ≤ (rho (j + m) * (2 * Λ)) * em w (j + m) * em v j * be v m := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r3 e0) e1) b0
          _ = 2 * Λ * em v j * (be w (j + m) * be v m) := by unfold be; ring
      · have z : em v j = 0 := em_zero_of (low_zero c)
        simp [hB, if_neg c, z])
  refine key.trans ?_
  have e1 : ∀ m ∈ lowSet Λ, ∑' j, B m j = ∑ j ∈ lowSet Λ, 2 * Λ * em v j * (be w (j + m) * be v m) := by
    intro m _
    rw [tsum_eq_sum (s := lowSet Λ) (fun j hj => by simp [hB, hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [hB, hj]
  rw [Finset.sum_congr rfl e1, Finset.sum_comm]
  have each : ∀ j ∈ lowSet Λ, ∑ m ∈ lowSet Λ, 2 * Λ * em v j * (be w (j + m) * be v m)
      ≤ Λ * em v j * (gradSq v + gradSq w) := by
    intro j _
    rw [← Finset.mul_sum]
    have c : ∑ m ∈ lowSet Λ, be w (j + m) * be v m ≤ (gradSq w + gradSq v) / 2 := by
      have a := amgm hw2 hv2 j
      have s : Summable fun m => be w (j + m) * be v m := by
        refine summable_of_ne_finset_zero (s := lowSet Λ) fun m hm => ?_
        have z : em v m = 0 := em_zero_of (low_zero hm)
        simp [be, z]
      have le := s.sum_le_tsum (lowSet Λ) (fun m _ => mul_nonneg (be_nn _ _) (be_nn _ _))
      have eq : ∑' m, be w (j + m) * be v m = ∑' m, be w (m + j) * be v m :=
        tsum_congr fun m => by rw [add_comm]
      rw [eq] at le
      exact le.trans a.2
    have nn : 0 ≤ 2 * Λ * em v j := mul_nonneg (by positivity) (em_nn _ _)
    refine (mul_le_mul_of_nonneg_left c nn).trans (le_of_eq ?_)
    ring
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]; unfold A0; rw [← hv]

def Dc (c : Fin 3) (f : Field) : Field := fun k a => Complex.I * ((k c : ℤ) : ℂ) * f k a

lemma real_Dc {f : Field} (h : IsRealField f) (c : Fin 3) : IsRealField (Dc c f) := fun k i => by
  unfold Dc
  rw [h k i]
  simp only [Pi.neg_apply, Int.cast_neg, star_mul', Complex.star_def, Complex.conj_I, map_intCast]
  ring

lemma inHs1_Dc {f : Field} (h : InHs 2 f) (c : Fin 3) : InHs 1 (Dc c f) := fun a => by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (h a : Summable fun k => weight 2 k ^ 2 * ‖f k a‖ ^ 2)
  have m := msq_nn k
  have hc : ((k c : ℤ) : ℝ) ^ 2 ≤ modeSq k :=
    Finset.single_le_sum (f := fun i => ((k i : ℤ) : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
  unfold Dc
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow, w1, w2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [sq_abs]
  nlinarith

lemma inHs0_Dc {f : Field} (h : InHs 2 f) (c : Fin 3) : InHs 0 (Dc c f) :=
  OpenObligations.Torus.Smooth.inHs_mono (by norm_num) (inHs1_Dc h c)

lemma tri3_Dc (v w : Field) (c : Fin 3) (k j : Mode) :
    tri3 v (Dc c w) (Dc c w) (k, j) = ((k c : ℤ) : ℂ) * (((k - j) c : ℤ) : ℂ) * tri3 v w w (k, j) := by
  unfold tri3 Dc
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [star_mul', Complex.star_def, Complex.conj_I, map_intCast]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-(((k c : ℤ) : ℂ) * (((k - j) c : ℤ) : ℂ) * (starRingEnd ℂ) (w k x) *
    (∑ i, v j i * (((k - j) i : ℤ) : ℂ)) * w (k - j) x)) * hI

def fall (v w : Field) (p : Mode × Mode) : ℂ :=
  (2 * π * Complex.I) * (((4 * π ^ 2 * dotm p.1 p.2 : ℝ) : ℂ) * tri3 v w w p)

lemma term_split (v w : Field) (k j : Mode) :
    term v w w (k, j) = fall v w (k, j)
      + (2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * ∑ c, tri3 v (Dc c w) (Dc c w) (k, j)) := by
  have e : waveSq k = 4 * π ^ 2 * dotm k j + 4 * π ^ 2 * ∑ c, ((k c : ℤ) : ℝ) * (((k - j) c : ℤ) : ℝ) := by
    unfold waveSq modeSq dotm
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Pi.sub_apply]; push_cast; ring
  unfold term fall
  simp only [tri3_Dc]
  rw [← Finset.sum_mul, e]
  push_cast
  ring

lemma T_vww_eq {v w : Field} (hv : InHs 2 v) (hw : InHs 2 w) (dv : DivFree v) (rw' : IsRealField w) :
    T v w w = ∑' p, fall v w p := by
  have sT := term_summable hv hw hw
  have sD : ∀ c : Fin 3, Summable (tri3 v (Dc c w) (Dc c w)) := fun c =>
    tri3_summable (P_bound 2 (by norm_num) v hv).1 (inHs1_Dc hw c) (inHs0_Dc hw c)
  have z : ∀ c : Fin 3, ∑' p, tri3 v (Dc c w) (Dc c w) p = 0 := fun c => transport_zero dv (real_Dc rw' c)
  have sS : Summable fun p => (2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * ∑ c, tri3 v (Dc c w) (Dc c w) p) :=
    ((summable_sum fun c _ => sD c).mul_left _).mul_left _
  have zS : ∑' p, (2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * ∑ c, tri3 v (Dc c w) (Dc c w) p) = 0 := by
    rw [tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum (fun c _ => sD c),
      Finset.sum_eq_zero (fun c _ => z c), mul_zero, mul_zero]
  have sF : Summable (fall v w) := by
    refine (sT.sub sS).congr fun p => ?_
    obtain ⟨k, j⟩ := p
    rw [term_split]; ring
  unfold T
  have e : ∀ p, term v w w p = fall v w p
      + (2 * π * Complex.I) * (((4 * π ^ 2 : ℝ) : ℂ) * ∑ c, tri3 v (Dc c w) (Dc c w) p) := fun p => by
    obtain ⟨k, j⟩ := p; exact term_split v w k j
  rw [tsum_congr e, sF.tsum_add sS, zS, add_zero]

lemma T_vww {f : Field} (h : InHs 2 f) (hd : DivFree f) (hr : IsRealField f) {Λ : ℝ} :
    ‖T (lowF Λ f) (highF Λ f) (highF Λ f)‖ ≤ A1 Λ f * gradSq (highF Λ f) := by
  set v := lowF Λ f with hv
  set w := highF Λ f with hw
  have hw2 : InHs 2 w := inHs_high h Λ
  have hv2 : InHs 2 v := inHs_low h Λ
  rw [T_vww_eq hv2 hw2 (div_low hd Λ) (real_high hr Λ)]
  have s : ∀ j, Summable (fun k => be w k * be w (k - j)) ∧ ∑' k, be w k * be w (k - j) ≤ gradSq w := by
    intro j
    have a := amgm hw2 hw2 (-j)
    have e : (fun k => be w k * be w (k - j)) = fun k => be w (k + -j) * be w k := by
      funext k; rw [mul_comm, sub_eq_add_neg]
    rw [e]
    exact ⟨a.1, a.2.trans (le_of_eq (by ring))⟩
  have key := norm_tsum_low2 (F := fall v w) (lowSet Λ) (fun j k => be v j * (be w k * be w (k - j)))
    (fun k j hj => by
      have z : v j = 0 := low_zero hj
      unfold fall tri3
      simp [z])
    (fun j _ => (s j).1.mul_left _)
    (fun k j _ => by
      unfold fall
      rw [norm_mul, norm_two_pi_I, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have d := dot_le k j
      have t := tri3_le v w w k j
      have ab : |4 * π ^ 2 * dotm k j| = 4 * π ^ 2 * |dotm k j| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 4 * π ^ 2)]
      rw [ab]
      have π0 := Real.pi_pos
      have step := mul_le_mul_of_nonneg_left (mul_le_mul d t (norm_nonneg _)
        (mul_nonneg (rho_nn k) (rho_nn j))) (by positivity : (0:ℝ) ≤ 2 * π)
      refine step.trans (le_of_eq ?_)
      unfold be
      rw [rho_eq (k - j)]
      ring)
  refine key.trans ?_
  have each : ∀ j ∈ lowSet Λ, ∑' k, be v j * (be w k * be w (k - j)) ≤ be v j * gradSq w := by
    intro j _
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (s j).2 (be_nn _ _)
  refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
  rw [← Finset.sum_mul]; rfl

lemma grad_split {f : Field} (h : InHs 2 f) (Λ : ℝ) : gradSq f = gradSq (lowF Λ f) + gradSq (highF Λ f) := by
  unfold gradSq
  rw [← (summable_grad (inHs_low h Λ)).tsum_add (summable_grad (inHs_high h Λ))]
  refine tsum_congr fun k => ?_
  rw [modeE_low, modeE_high]; split_ifs <;> ring

lemma grad_low_eq (Λ : ℝ) (f : Field) : gradSq (lowF Λ f) = ∑ k ∈ lowSet Λ, waveSq k * modeE f k := by
  unfold gradSq
  rw [tsum_eq_sum (s := lowSet Λ)]
  · exact Finset.sum_congr rfl fun k hk => by rw [modeE_low, if_pos (mem_lowSet.1 hk)]
  · intro k hk; rw [modeE_low, if_neg (fun c => hk (mem_lowSet.2 c)), mul_zero]

lemma grad_high_eq {f : Field} (h : InHs 2 f) (Λ : ℝ) :
    gradSq (highF Λ f) = gradSq f - ∑ k ∈ lowSet Λ, waveSq k * modeE f k := by
  rw [← grad_low_eq, grad_split h Λ]; ring

lemma lap_high_eq {f : Field} (h : InHs 2 f) (Λ : ℝ) :
    lapSq (highF Λ f) = lapSq f - ∑ k ∈ lowSet Λ, waveSq k ^ 2 * modeE f k := by
  have s := (lap_split h).summable
  have s' := (lap_split (inHs_high h Λ)).summable
  have e := s.tsum_sub s'
  rw [tsum_eq_sum (s := lowSet Λ) (fun k hk => by
    rw [modeE_high, if_neg (fun c => hk (mem_lowSet.2 c)), sub_self])] at e
  have e2 : ∑ k ∈ lowSet Λ, (waveSq k ^ 2 * modeE f k - waveSq k ^ 2 * modeE (highF Λ f) k)
      = ∑ k ∈ lowSet Λ, waveSq k ^ 2 * modeE f k :=
    Finset.sum_congr rfl fun k hk => by rw [modeE_high, if_pos (mem_lowSet.1 hk), mul_zero, sub_zero]
  rw [e2] at e
  unfold lapSq
  linarith

lemma total_nn (f : Field) : 0 ≤ total f := tsum_nonneg fun k => modeE_nn f k

lemma low_sum_le {f : Field} (h : InHs 2 f) (S : Finset Mode) : ∑ k ∈ S, modeE f k ≤ total f :=
  (summable_modeE h).sum_le_tsum S fun k _ => modeE_nn f k

lemma A_bounds {f : Field} (h : InHs 2 f) (m : f 0 = 0) {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    Λ * A0 Λ f ≤ Real.sqrt (Λ ^ 5 * total f) / 3 ∧ A1 Λ f ≤ Real.sqrt (Λ ^ 5 * total f) / 3 := by
  set v := lowF Λ f with hv
  have v0 : v 0 = 0 := by rw [hv]; unfold lowF; split_ifs <;> simp [m]
  have c := card_low Λ
  rw [abs_of_nonneg hΛ] at c
  have E0 := total_nn f
  have vf : ∀ k ∈ lowSet Λ, modeE v k = modeE f k := fun k hk => by
    rw [hv, modeE_low, if_pos (mem_lowSet.1 hk)]
  have se : ∑ k ∈ (lowSet Λ).erase 0, em v k ^ 2 ≤ total f := by
    have : ∑ k ∈ (lowSet Λ).erase 0, em v k ^ 2 = ∑ k ∈ (lowSet Λ).erase 0, modeE f k :=
      Finset.sum_congr rfl fun k hk => by rw [em_sq, vf k (Finset.mem_of_mem_erase hk)]
    rw [this]; exact low_sum_le h _
  have sb : ∑ k ∈ (lowSet Λ).erase 0, be v k ^ 2 ≤ Λ ^ 2 * total f := by
    have : ∑ k ∈ (lowSet Λ).erase 0, be v k ^ 2 ≤ ∑ k ∈ (lowSet Λ).erase 0, Λ ^ 2 * modeE f k :=
      Finset.sum_le_sum fun k hk => by
        have hk' := Finset.mem_of_mem_erase hk
        rw [be_sq, vf k hk']
        exact mul_le_mul_of_nonneg_right (mem_lowSet.1 hk') (modeE_nn _ _)
    refine this.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (low_sum_le h _) (sq_nonneg _)
  have a0 : A0 Λ f = ∑ k ∈ (lowSet Λ).erase 0, em v k := by
    unfold A0; rw [← hv, Finset.sum_erase _ (em_zero_of v0)]
  have a1 : A1 Λ f = ∑ k ∈ (lowSet Λ).erase 0, be v k := by
    unfold A1; rw [← hv, Finset.sum_erase _ (by simp [be, em_zero_of v0])]
  have q0 : A0 Λ f ^ 2 ≤ Λ ^ 3 / 9 * total f := by
    rw [a0]
    exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul c se (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  have q1 : A1 Λ f ^ 2 ≤ Λ ^ 3 / 9 * (Λ ^ 2 * total f) := by
    rw [a1]
    exact sq_sum_le_card_mul_sum_sq.trans (mul_le_mul c sb (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  constructor
  · have : (3 * (Λ * A0 Λ f)) ^ 2 ≤ Λ ^ 5 * total f := by
      have := mul_le_mul_of_nonneg_left q0 (by positivity : (0:ℝ) ≤ 9 * Λ ^ 2)
      nlinarith
    have := (le_abs_self _).trans (Real.abs_le_sqrt this)
    linarith
  · have : (3 * A1 Λ f) ^ 2 ≤ Λ ^ 5 * total f := by
      nlinarith
    have := (le_abs_self _).trans (Real.abs_le_sqrt this)
    linarith

def highProd (Λ : ℝ) (f : Field) : ℝ := stretching f + ∑ k ∈ lowSet Λ, waveSq k * transfer f k

lemma transfer_tri {f : Field} (hf : InHs 2 f) (k : Mode) :
    transfer f k = ((2 * π * Complex.I) * ∑' j, tri3 f f f (k, j)).re := by
  have hN := fun a => (Nform_bound 2 (by norm_num) k a f f hf hf).1
  have ht : ∀ j, tri3 f f f (k, j) = ∑ a, star (f k a) * ((∑ i, f j i * (((k - j) i : ℤ) : ℂ)) * f (k - j) a) :=
    fun _ => rfl
  have e0 : ∑ a, star (f k a) * nonlin f k a = (2 * π * Complex.I) * ∑' j, tri3 f f f (k, j) := by
    simp only [ht]
    rw [Summable.tsum_finsetSum fun a _ => (hN a).mul_left _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_mul_left]; unfold nonlin; ring
  unfold transfer; rw [e0]

lemma T_re {a b c : Field} (ha : InHs 2 a) (hb : InHs 2 b) (hc : InHs 2 c) :
    Summable (fun k => (∑' j, term a b c (k, j)).re) ∧ (T a b c).re = ∑' k, (∑' j, term a b c (k, j)).re := by
  have s := term_summable ha hb hc
  have s2 : Summable fun k => ∑' j, term a b c (k, j) := s.prod
  refine ⟨(Complex.hasSum_re s2.hasSum).summable, ?_⟩
  unfold T
  rw [s.tsum_prod, Complex.re_tsum s2]

lemma fibre_eq {f c : Field} (hf : InHs 2 f) (k : Mode) (hk : ∀ a, c k a = f k a) :
    (∑' j, term f f c (k, j)).re = waveSq k * transfer f k := by
  have e : ∀ j, term f f c (k, j) = (waveSq k : ℂ) * ((2 * π * Complex.I) * tri3 f f f (k, j)) := by
    intro j
    have t : tri3 f f c (k, j) = tri3 f f f (k, j) := by unfold tri3; simp only [hk]
    unfold term; rw [t]; ring
  rw [tsum_congr e, tsum_mul_left, tsum_mul_left, Complex.re_ofReal_mul, ← transfer_tri hf]

lemma highProd_T {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (Λ : ℝ) :
    highProd Λ f = -(T f f (highF Λ f)).re := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) h3
  have s := stretching_survives h3 hd hr
  obtain ⟨sT, eT⟩ := T_re h2 h2 (inHs_high h2 Λ)
  have each : ∀ k, (∑' j, term f f (highF Λ f) (k, j)).re
      = waveSq k * transfer f k - (if k ∈ lowSet Λ then waveSq k * transfer f k else 0) := by
    intro k
    by_cases c : waveSq k ≤ Λ ^ 2
    · have z : ∀ j, term f f (highF Λ f) (k, j) = 0 := fun j => by
        have zz : highF Λ f k = 0 := if_pos c
        unfold term tri3; simp [zz]
      rw [if_pos (mem_lowSet.2 c)]; simp [z]
    · rw [if_neg (fun m => c (mem_lowSet.1 m)), sub_zero]
      exact fibre_eq h2 k fun a => by unfold highF; rw [if_neg c]
  have sl : Summable fun k => if k ∈ lowSet Λ then waveSq k * transfer f k else 0 :=
    summable_of_ne_finset_zero (s := lowSet Λ) fun k hk => if_neg hk
  have el : ∑' k, (if k ∈ lowSet Λ then waveSq k * transfer f k else 0) = ∑ k ∈ lowSet Λ, waveSq k * transfer f k := by
    rw [tsum_eq_sum (s := lowSet Λ) (fun k hk => if_neg hk)]
    exact Finset.sum_congr rfl fun k hk => if_pos hk
  rw [eT, tsum_congr each, s.summable.tsum_sub sl, s.tsum_eq, el]
  unfold highProd; ring

lemma stretching_T {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) :
    stretching f = -(T f f f).re := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) h3
  have s := stretching_survives h3 hd hr
  obtain ⟨_, eT⟩ := T_re h2 h2 h2
  rw [eT, tsum_congr fun k => fibre_eq h2 k fun _ => rfl, s.tsum_eq, neg_neg]

lemma tri3_split {x y f : Field} (hx : ∀ k a, f k a = x k a + y k a) (c : Field) (p : Mode × Mode) :
    tri3 f f c p = tri3 x x c p + tri3 x y c p + tri3 y x c p + tri3 y y c p := by
  unfold tri3
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Fin.sum_univ_three, hx]
  ring

theorem low_leg_bound {f : Field} (h3 : InHs 3 f) (hd : DivFree f) (hr : IsRealField f) (m : f 0 = 0)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    |highProd Λ f - stretching (highF Λ f)| ≤ 4 / 3 * Real.sqrt (Λ ^ 5 * total f) * gradSq f := by
  have h2 : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) h3
  have w3 : InHs 3 (highF Λ f) := inHs_high h3 Λ
  have w2' : InHs 2 (highF Λ f) := inHs_high h2 Λ
  have v2 : InHs 2 (lowF Λ f) := inHs_low h2 Λ
  have p1 := highProd_T h3 hd hr Λ
  have p2 := stretching_T w3 (div_high hd Λ) (real_high hr Λ)
  have sp : T f f (highF Λ f) = T (lowF Λ f) (lowF Λ f) (highF Λ f) + T (lowF Λ f) (highF Λ f) (highF Λ f)
      + T (highF Λ f) (lowF Λ f) (highF Λ f) + T (highF Λ f) (highF Λ f) (highF Λ f) := by
    have s1 := term_summable v2 v2 w2'
    have s2 := term_summable v2 w2' w2'
    have s3 := term_summable w2' v2 w2'
    have s4 := term_summable w2' w2' w2'
    unfold T
    rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3, ← ((s1.add s2).add s3).tsum_add s4]
    refine tsum_congr fun p => ?_
    unfold term
    rw [tri3_split (x := lowF Λ f) (y := highF Λ f) (fun k a => split_entry Λ f k a)]
    ring
  have eq : highProd Λ f - stretching (highF Λ f) = -((T (lowF Λ f) (lowF Λ f) (highF Λ f)).re
      + (T (lowF Λ f) (highF Λ f) (highF Λ f)).re + (T (highF Λ f) (lowF Λ f) (highF Λ f)).re) := by
    rw [p1, p2, sp]; simp only [Complex.add_re]; ring
  rw [eq, abs_neg]
  refine (abs_add_three _ _ _).trans ?_
  have a := (Complex.abs_re_le_norm _).trans (T_vvw h2 hΛ)
  have b := (Complex.abs_re_le_norm _).trans (T_vww h2 hd hr (Λ := Λ))
  have c := (Complex.abs_re_le_norm _).trans (T_wvw h2 hΛ)
  obtain ⟨q0, q1⟩ := A_bounds h2 m hΛ
  have gs := grad_split h2 Λ
  have gl := gradSq_nn (lowF Λ f)
  have gh := gradSq_nn (highF Λ f)
  have G0 := gradSq_nn f
  have s0 := Real.sqrt_nonneg (Λ ^ 5 * total f)
  rw [← gs] at a
  have a' := a.trans (mul_le_mul_of_nonneg_right q0 G0)
  have bc : A1 Λ f * gradSq (highF Λ f) + 2 * A1 Λ f * gradSq (highF Λ f)
      ≤ Real.sqrt (Λ ^ 5 * total f) * gradSq f := by
    have : gradSq (highF Λ f) ≤ gradSq f := by linarith
    have k := mul_le_mul q1 this gh (div_nonneg s0 (by norm_num))
    nlinarith [k]
  have := add_le_add (add_le_add a' b) c
  refine this.trans ?_
  nlinarith [bc]

variable {ν T' : ℝ} {u₀ : Field} {u : ℝ → Field}

theorem high_balance (hν : 0 < ν) (hu : MildSolution 2 ν T' u₀ u) (hD : Data u₀) (Λ : ℝ) {t1 t2 : ℝ}
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ T') :
    IntervalIntegrable (fun t => highProd Λ (u t)) volume t1 t2 ∧
    IntervalIntegrable (fun t => lapSq (highF Λ (u t))) volume t1 t2 ∧
    gradSq (highF Λ (u t2)) + 2 * ν * ∫ t in t1..t2, lapSq (highF Λ (u t))
      = gradSq (highF Λ (u t1)) + 2 * ∫ t in t1..t2, highProd Λ (u t) := by
  have hT : 0 ≤ T' := h1.trans (h12.trans h2)
  have uA : MildSolution 2 ν t1 u₀ u := mild_horizon hu (h12.trans h2)
  have uB : MildSolution 2 ν t2 u₀ u := mild_horizon hu h2
  obtain ⟨iH1, iS1, b1⟩ := gradient_balance h1 hν uA hD.div hD.real
  obtain ⟨iH2, iS2, b2⟩ := gradient_balance (h1.trans h12) hν uB hD.div hD.real
  have s02 : uIcc t1 t2 ⊆ uIcc (0:ℝ) t2 := by
    rw [uIcc_of_le h12, uIcc_of_le (h1.trans h12)]; exact Icc_subset_Icc h1 le_rfl
  have iH := iH2.mono_set s02
  have iS := iS2.mono_set s02
  have sub : Icc t1 t2 ⊆ Icc (0:ℝ) T' := Icc_subset_Icc h1 h2
  set S := lowSet Λ with hS
  have mc : ∀ k, ContinuousOn (fun t => modeE (u t) k) (Icc t1 t2) := fun k => (modeE_cont hT hu k).mono sub
  have tc : ∀ k, ContinuousOn (fun t => transfer (u t) k) (Icc t1 t2) := fun k => (transfer_cont hT hu k).mono sub
  have intv : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc t1 t2) → IntervalIntegrable g volume t1 t2 := fun c => by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le h12]
  set L : ℝ → ℝ := fun t => ∑ k ∈ S, waveSq k * modeE (u t) k with hL
  set P : ℝ → ℝ := fun t => ∑ k ∈ S, waveSq k ^ 2 * modeE (u t) k with hP
  set Q : ℝ → ℝ := fun t => ∑ k ∈ S, waveSq k * transfer (u t) k with hQ
  have Lc : ContinuousOn L (Icc t1 t2) := continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (mc k)
  have Pc : ContinuousOn P (Icc t1 t2) := continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (mc k)
  have Qc : ContinuousOn Q (Icc t1 t2) := continuousOn_finsetSum _ fun k _ => continuousOn_const.mul (tc k)
  have iP := intv Pc
  have iQ := intv Qc
  have der : ∀ t ∈ Ioo t1 t2, HasDerivAt L (-(2 * ν) * P t - 2 * Q t) t := by
    intro t ht
    have ht' : t ∈ Ioo (0:ℝ) T' := ⟨lt_of_le_of_lt h1 ht.1, lt_of_lt_of_le ht.2 h2⟩
    have d : HasDerivAt L (∑ k ∈ S, waveSq k * (-(2 * ν) * (waveSq k * modeE (u t) k) - 2 * transfer (u t) k)) t :=
      HasDerivAt.fun_sum fun k _ => (modeE_deriv hu hD.div k ht').const_mul (waveSq k)
    refine d.congr_deriv ?_
    simp only [hP, hQ, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have ftc : ∫ t in t1..t2, (-(2 * ν) * P t - 2 * Q t) = L t2 - L t1 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12 Lc der ((iP.const_mul _).sub (iQ.const_mul _))
  rw [intervalIntegral.integral_sub (iP.const_mul _) (iQ.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at ftc
  have cl : ∀ t ∈ Icc t1 t2, InHs 2 (u t) := fun t ht => (cls_along hν hu hD (sub ht)).h2
  have eH : ∀ t ∈ uIcc t1 t2, lapSq (highF Λ (u t)) = lapSq (u t) - P t := by
    intro t ht; rw [uIcc_of_le h12] at ht; exact lap_high_eq (cl t ht) Λ
  have eS : ∀ t ∈ uIcc t1 t2, highProd Λ (u t) = stretching (u t) + Q t := fun t _ => rfl
  have iHh : IntervalIntegrable (fun t => lapSq (highF Λ (u t))) volume t1 t2 :=
    (iH.sub iP).congr fun t ht => (eH t (uIoc_subset_uIcc ht)).symm
  have iPh : IntervalIntegrable (fun t => highProd Λ (u t)) volume t1 t2 := iS.add iQ
  refine ⟨iPh, iHh, ?_⟩
  have i1 : ∫ t in t1..t2, lapSq (highF Λ (u t)) = (∫ t in t1..t2, lapSq (u t)) - ∫ t in t1..t2, P t := by
    rw [intervalIntegral.integral_congr eH, intervalIntegral.integral_sub iH iP]
  have i2 : ∫ t in t1..t2, highProd Λ (u t) = (∫ t in t1..t2, stretching (u t)) + ∫ t in t1..t2, Q t := by
    rw [intervalIntegral.integral_congr eS, intervalIntegral.integral_add iS iQ]
  have j1 := intervalIntegral.integral_interval_sub_left iH2 iH1
  have j2 := intervalIntegral.integral_interval_sub_left iS2 iS1
  have g1 := grad_high_eq (cl t1 (left_mem_Icc.2 h12)) Λ
  have g2 := grad_high_eq (cl t2 (right_mem_Icc.2 h12)) Λ
  have L1 : ∑ k ∈ lowSet Λ, waveSq k * modeE (u t1) k = L t1 := rfl
  have L2 : ∑ k ∈ lowSet Λ, waveSq k * modeE (u t2) k = L t2 := rfl
  rw [L1] at g1
  rw [L2] at g2
  rw [i1, i2, g1, g2, ← j1, ← j2]
  linear_combination b2 - b1 + ftc

lemma energy_between (hν : 0 < ν) (hu : MildSolution 2 ν T' u₀ u) (hD : Data u₀) {t1 t : ℝ}
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t) (h2 : t ≤ T') :
    total (u t) + 2 * ν * ∫ s in t1..t, gradSq (u s) = total (u t1) := by
  have hT : 0 ≤ T' := h1.trans (h12.trans h2)
  have a := energy_along hν hu hD (t := t1) ⟨h1, h12.trans h2⟩
  have b := energy_along hν hu hD (t := t) ⟨h1.trans h12, h2⟩
  have gi : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → y ≤ T' → IntervalIntegrable (fun s => gradSq (u s)) volume x y := by
    intro x y hx hxy hy
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le hxy]
    exact (gradSq_cont hu).mono (Icc_subset_Icc hx hy)
  have j := intervalIntegral.integral_interval_sub_left (gi le_rfl (h1.trans h12) h2) (gi le_rfl h1 (h12.trans h2))
  rw [b, a, ← j]; ring

theorem growth_needs_high_self (hν : 0 < ν) (hu : MildSolution 2 ν T' u₀ u) (hD : Data u₀) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    {t1 t2 : ℝ} (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ T') :
    IntervalIntegrable (fun t => stretching (highF Λ (u t))) volume t1 t2 ∧
    gradSq (u t2) - gradSq (u t1) - Λ ^ 2 * total (u t1)
        - 4 / 3 * Real.sqrt (Λ ^ 5 * total (u t1)) * total (u t1) / ν
      ≤ 2 * ∫ t in t1..t2, (stretching (highF Λ (u t)) - ν * lapSq (highF Λ (u t))) ∧
    2 * ∫ t in t1..t2, (stretching (highF Λ (u t)) - ν * lapSq (highF Λ (u t)))
      ≤ gradSq (u t2) + 4 / 3 * Real.sqrt (Λ ^ 5 * total (u t1)) * total (u t1) / ν := by
  have hT : 0 ≤ T' := h1.trans (h12.trans h2)
  obtain ⟨iP, iH, bal⟩ := high_balance hν hu hD Λ h1 h12 h2
  have sub : Icc t1 t2 ⊆ Icc (0:ℝ) T' := Icc_subset_Icc h1 h2
  have cl : ∀ t ∈ Icc t1 t2, Cls (u t) := fun t ht => cls_along hν hu hD (sub ht)
  set e1 := total (u t1) with he1
  set c := 4 / 3 * Real.sqrt (Λ ^ 5 * e1) with hc
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have gi : IntervalIntegrable (fun s => gradSq (u s)) volume t1 t2 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h12]; exact (gradSq_cont hu).mono sub
  have energy : ∀ t ∈ Icc t1 t2, total (u t) ≤ e1 := by
    intro t ht
    have a := energy_between hν hu hD h1 ht.1 (ht.2.trans h2)
    have nn : 0 ≤ ∫ s in t1..t, gradSq (u s) :=
      intervalIntegral.integral_nonneg ht.1 fun s _ => gradSq_nn _
    have := mul_nonneg (by positivity : (0:ℝ) ≤ 2 * ν) nn
    linarith
  have pt : ∀ t ∈ Icc t1 t2, |highProd Λ (u t) - stretching (highF Λ (u t))| ≤ c * gradSq (u t) := by
    intro t ht
    have k := cl t ht
    refine (low_leg_bound k.h3 k.div k.real k.mean hΛ).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (gradSq_nn _)
    rw [hc]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
    exact mul_le_mul_of_nonneg_left (energy t ht) (pow_nonneg hΛ 5)

  have meas : AEStronglyMeasurable (fun t => stretching (highF Λ (u t))) (volume.restrict (Ioc t1 t2)) := by
    have gc : ∀ k a, ContinuousOn (fun t => highF Λ (u t) k a) (Icc t1 t2) := fun k a => by
      by_cases hk : waveSq k ≤ Λ ^ 2
      · have : (fun t => highF Λ (u t) k a) = fun _ => (0:ℂ) := by
          funext t; unfold highF; rw [if_pos hk]; rfl
        rw [this]; exact continuousOn_const
      · have : (fun t => highF Λ (u t) k a) = fun t => u t k a := by
          funext t; unfold highF; rw [if_neg hk]
        rw [this]; exact (mode_cont hT hu k a).mono sub
    have vc : ∀ k a, ContinuousOn (fun t => vort (highF Λ (u t)) k a) (Icc t1 t2) := fun k a => by
      fin_cases a
      · exact continuousOn_const.mul ((continuousOn_const.mul (gc k 2)).sub (continuousOn_const.mul (gc k 1)))
      · exact continuousOn_const.mul ((continuousOn_const.mul (gc k 0)).sub (continuousOn_const.mul (gc k 2)))
      · exact continuousOn_const.mul ((continuousOn_const.mul (gc k 1)).sub (continuousOn_const.mul (gc k 0)))
    have tc : ∀ p : Mode × Mode, ContinuousOn (fun t => tri3 (vort (highF Λ (u t))) (highF Λ (u t))
        (vort (highF Λ (u t))) p) (Icc t1 t2) := fun p => by
      unfold tri3
      exact continuousOn_finsetSum _ fun a _ => ((vc p.1 a).star).mul
        ((continuousOn_finsetSum _ fun i _ => (vc p.2 i).mul continuousOn_const).mul (gc (p.1 - p.2) a))
    have sm : AEStronglyMeasurable (fun t => ∑' p, tri3 (vort (highF Λ (u t))) (highF Λ (u t))
        (vort (highF Λ (u t))) p) (volume.restrict (Ioc t1 t2)) := by
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Mode × Mode)))
        (f := fun S t => ∑ p ∈ S, tri3 (vort (highF Λ (u t))) (highF Λ (u t)) (vort (highF Λ (u t))) p)
        (fun S => ((continuousOn_finsetSum S fun p _ => tc p).mono Ioc_subset_Icc_self).aestronglyMeasurable
          measurableSet_Ioc) ?_
      refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
      have k := cl t (Ioc_subset_Icc_self ht)
      have w3 : InHs 3 (highF Λ (u t)) := inHs_high k.h3 Λ
      have hv2 : InHs 2 (vort (highF Λ (u t))) := vort_inHs (by norm_num; exact w3)
      have su : Summable (tri3 (vort (highF Λ (u t))) (highF Λ (u t)) (vort (highF Λ (u t)))) :=
        tri3_summable (P_bound 2 (by norm_num) _ hv2).1 (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) w3)
          (OpenObligations.Torus.Smooth.inHs_mono (by norm_num) hv2)
      exact su.hasSum
    unfold stretching
    exact Complex.continuous_re.comp_aestronglyMeasurable ((sm.const_mul _).const_mul _)
  have iS : IntervalIntegrable (fun t => stretching (highF Λ (u t))) volume t1 t2 := by
    have maj : IntervalIntegrable (fun t => ‖highProd Λ (u t)‖ + c * gradSq (u t)) volume t1 t2 :=
      iP.norm.add (gi.const_mul c)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12] at maj ⊢
    refine Integrable.mono' maj meas ?_
    refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_)
    have a := pt t (Ioc_subset_Icc_self ht)
    have b := abs_sub_abs_le_abs_sub (stretching (highF Λ (u t))) (highProd Λ (u t))
    rw [abs_sub_comm] at b
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have iR : IntervalIntegrable (fun t => highProd Λ (u t) - stretching (highF Λ (u t))) volume t1 t2 := iP.sub iS
  have G0 : 0 ≤ ∫ s in t1..t2, gradSq (u s) := intervalIntegral.integral_nonneg h12 fun s _ => gradSq_nn _
  have GB : 2 * ν * ∫ s in t1..t2, gradSq (u s) ≤ e1 := by
    have a := energy_between hν hu hD h1 h12 h2
    have := total_nn (u t2)
    linarith
  have up : ∫ t in t1..t2, (highProd Λ (u t) - stretching (highF Λ (u t))) ≤ c * ∫ s in t1..t2, gradSq (u s) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on h12 iR (gi.const_mul c) fun t ht => (le_abs_self _).trans (pt t ht)
  have dn : -(c * ∫ s in t1..t2, gradSq (u s)) ≤ ∫ t in t1..t2, (highProd Λ (u t) - stretching (highF Λ (u t))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_mono_on h12 (gi.const_mul c).neg iR fun t ht => neg_le_of_abs_le (pt t ht)
  have Rb : 2 * (c * ∫ s in t1..t2, gradSq (u s)) ≤ c * e1 / ν := by
    rw [le_div_iff₀ hν]
    have := mul_le_mul_of_nonneg_left GB c0
    nlinarith
  have split : ∫ t in t1..t2, (stretching (highF Λ (u t)) - ν * lapSq (highF Λ (u t)))
      = ((∫ t in t1..t2, highProd Λ (u t)) - ν * ∫ t in t1..t2, lapSq (highF Λ (u t)))
        - ∫ t in t1..t2, (highProd Λ (u t) - stretching (highF Λ (u t))) := by
    rw [intervalIntegral.integral_sub iS (iH.const_mul ν), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub iP iS]
    ring
  have g2 := grad_high_eq (cl t2 (right_mem_Icc.2 h12)).h2 Λ
  have low2 : ∑ k ∈ lowSet Λ, waveSq k * modeE (u t2) k ≤ Λ ^ 2 * e1 := by
    have a : ∑ k ∈ lowSet Λ, waveSq k * modeE (u t2) k ≤ ∑ k ∈ lowSet Λ, Λ ^ 2 * modeE (u t2) k :=
      Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (mem_lowSet.1 hk) (modeE_nn _ _)
    refine a.trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      ((low_sum_le (cl t2 (right_mem_Icc.2 h12)).h2 _).trans (energy t2 (right_mem_Icc.2 h12))) (sq_nonneg _)
  have h2le : gradSq (highF Λ (u t2)) ≤ gradSq (u t2) := by
    have a := grad_split (cl t2 (right_mem_Icc.2 h12)).h2 Λ
    have := gradSq_nn (lowF Λ (u t2))
    linarith
  have h1le : gradSq (highF Λ (u t1)) ≤ gradSq (u t1) := by
    have a := grad_split (cl t1 (left_mem_Icc.2 h12)).h2 Λ
    have := gradSq_nn (lowF Λ (u t1))
    linarith
  have h1nn := gradSq_nn (highF Λ (u t1))
  refine ⟨iS, ?_, ?_⟩
  · rw [split]; linarith
  · rw [split]; linarith

lemma data_terms {e g M L : ℝ} (e0 : 0 ≤ e) (g0 : 0 ≤ g) (L0 : 0 ≤ L) (hM : e * g ≤ M) :
    (L * g) ^ 2 * e ≤ L ^ 2 * M * g ∧ Real.sqrt ((L * g) ^ 5 * e) * e ≤ Real.sqrt (L ^ 5 * M ^ 3) * g := by
  have eg : 0 ≤ e * g := mul_nonneg e0 g0
  have M0 : 0 ≤ M := eg.trans hM
  refine ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left hM (mul_nonneg (sq_nonneg L) g0)
    nlinarith
  · refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) e0)
      (mul_nonneg (Real.sqrt_nonneg _) g0) two_ne_zero).1 ?_
    rw [mul_pow (Real.sqrt _) e, mul_pow (Real.sqrt _) g, Real.sq_sqrt (mul_nonneg (pow_nonneg (mul_nonneg L0 g0) 5) e0),
      Real.sq_sqrt (mul_nonneg (pow_nonneg L0 5) (pow_nonneg M0 3))]
    have c := pow_le_pow_left₀ eg hM 3
    have := mul_le_mul_of_nonneg_left c (mul_nonneg (pow_nonneg L0 5) (sq_nonneg g))
    nlinarith

theorem amplification_needs_high_self (hu : MildSolution 2 1 T' u₀ u) (hD : Data u₀) {t1 t2 M L K : ℝ}
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ T') (hL : 0 ≤ L)
    (hM : total (u t1) * gradSq (u t1) ≤ M) (hK : K * gradSq (u t1) ≤ gradSq (u t2)) :
    (K - 1 - L ^ 2 * M - 4 / 3 * Real.sqrt (L ^ 5 * M ^ 3)) * gradSq (u t1)
      ≤ 2 * ∫ t in t1..t2, (stretching (highF (L * gradSq (u t1)) (u t))
          - lapSq (highF (L * gradSq (u t1)) (u t))) := by
  have G0 := gradSq_nn (u t1)
  have h := (growth_needs_high_self one_pos hu hD (mul_nonneg hL G0) h1 h12 h2).2.1
  simp only [one_mul, div_one] at h
  obtain ⟨a, b⟩ := data_terms (total_nn (u t1)) G0 hL hM
  refine le_trans ?_ h
  nlinarith [a, b]

theorem duration_le (hu : MildSolution 2 1 T' u₀ u) (hD : Data u₀) {t1 t2 M g : ℝ} (h1 : 0 ≤ t1) (h12 : t1 ≤ t2)
    (h2 : t2 ≤ T') (hg : 0 ≤ g) (hM : total (u t1) * g ≤ M) (low : ∀ t ∈ Icc t1 t2, g ≤ gradSq (u t)) :
    2 * g ^ 2 * (t2 - t1) ≤ M := by
  have sub : Icc t1 t2 ⊆ Icc (0:ℝ) T' := Icc_subset_Icc h1 h2
  have gi : IntervalIntegrable (fun s => gradSq (u s)) volume t1 t2 := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le h12]; exact (gradSq_cont hu).mono sub
  have a := energy_between one_pos hu hD h1 h12 h2
  have b : g * (t2 - t1) ≤ ∫ s in t1..t2, gradSq (u s) := by
    have := intervalIntegral.integral_mono_on h12 (intervalIntegrable_const (c := g)) gi low
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have c := total_nn (u t2)
  have d : 2 * (g * (t2 - t1)) ≤ total (u t1) := by linarith
  have := mul_le_mul_of_nonneg_left d hg
  nlinarith

theorem high_persists (hu : MildSolution 2 1 T' u₀ u) (hD : Data u₀) {t1 t M L g : ℝ} (h1 : 0 ≤ t1) (h12 : t1 ≤ t)
    (h2 : t ≤ T') (hg : 0 ≤ g) (hM : total (u t1) * g ≤ M) (low : g ≤ gradSq (u t)) :
    (1 - L ^ 2 * M) * g ≤ gradSq (highF (L * g) (u t)) ∧
    (L * g) ^ 2 * gradSq (highF (L * g) (u t)) ≤ lapSq (highF (L * g) (u t)) := by
  have k := cls_along one_pos hu hD (t := t) ⟨h1.trans h12, h2⟩
  have en : total (u t) ≤ total (u t1) := by
    have a := energy_between one_pos hu hD h1 h12 h2
    have nn : 0 ≤ ∫ s in t1..t, gradSq (u s) := intervalIntegral.integral_nonneg h12 fun s _ => gradSq_nn _
    linarith
  constructor
  · have g2 := grad_high_eq k.h2 (L * g)
    have low2 : ∑ x ∈ lowSet (L * g), waveSq x * modeE (u t) x ≤ (L * g) ^ 2 * total (u t1) := by
      have a : ∑ x ∈ lowSet (L * g), waveSq x * modeE (u t) x ≤ ∑ x ∈ lowSet (L * g), (L * g) ^ 2 * modeE (u t) x :=
        Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (mem_lowSet.1 hx) (modeE_nn _ _)
      refine a.trans ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((low_sum_le k.h2 _).trans en) (sq_nonneg _)
    have m := mul_le_mul_of_nonneg_left hM (mul_nonneg (sq_nonneg L) hg)
    nlinarith
  · have sH := (lap_split (inHs_high k.h2 (L * g))).summable
    have sG := (summable_grad (inHs_high k.h2 (L * g))).mul_left ((L * g) ^ 2)
    have le : ∀ x, (L * g) ^ 2 * (waveSq x * modeE (highF (L * g) (u t)) x)
        ≤ waveSq x ^ 2 * modeE (highF (L * g) (u t)) x := by
      intro x
      rw [modeE_high]
      split_ifs with c
      · simp
      · have w := OpenObligations.Torus.Energy.waveSq_nn x
        have m := mul_nonneg w (modeE_nn (u t) x)
        have := mul_le_mul_of_nonneg_right (le_of_lt (not_le.1 c)) m
        nlinarith
    have := sG.tsum_le_tsum le sH
    rw [tsum_mul_left] at this
    exact this

theorem duration_ge (hu : MildSolution 2 1 T' u₀ u) (hD : Data u₀) (h0 : 0 < total u₀) {t1 t2 K g : ℝ}
    (h1 : 0 ≤ t1) (h12 : t1 ≤ t2) (h2 : t2 ≤ T') (hg : 0 < g) (hK : 0 < K)
    (a : gradSq (u t1) = g) (b : gradSq (u t2) = K * g) :
    64 * π ^ 2 / 3 * (1 - 1 / K ^ 2) / g ^ 2 ≤ t2 - t1 := by
  have h := inv_sq_lower one_pos hu hD h0 h1 h12 h2
  rw [a, b] at h
  have π0 := Real.pi_pos
  simp only [one_pow, mul_one] at h
  have e : ((K * g) ^ 2)⁻¹ = (g ^ 2)⁻¹ * (1 / K ^ 2) := by rw [mul_pow, mul_inv, one_div, mul_comm]
  rw [e] at h
  have k : (g ^ 2)⁻¹ * (1 - 1 / K ^ 2) ≤ 3 / (64 * π ^ 2) * (t2 - t1) := by
    rw [mul_sub, mul_one]; linarith
  have c : 0 < 64 * π ^ 2 / 3 := by positivity
  have := mul_le_mul_of_nonneg_left k c.le
  have r : 64 * π ^ 2 / 3 * (3 / (64 * π ^ 2) * (t2 - t1)) = t2 - t1 := by field_simp
  rw [r] at this
  refine le_trans (le_of_eq ?_) this
  rw [div_eq_mul_inv]; ring

theorem first_times {φ : ℝ → ℝ} {a s g K : ℝ} (has : a ≤ s) (hφ : ContinuousOn φ (Icc a s))
    (ha : φ a = g) (hg : 0 ≤ g) (hK : 1 ≤ K) (hs : K * g ≤ φ s) :
    ∃ t1 t2, a ≤ t1 ∧ t1 ≤ t2 ∧ t2 ≤ s ∧ φ t1 = g ∧ φ t2 = K * g ∧ ∀ t ∈ Icc t1 t2, g ≤ φ t ∧ φ t ≤ K * g := by
  have gK : g ≤ K * g := by nlinarith
  set A : Set ℝ := Icc a s ∩ φ ⁻¹' Ici (K * g) with hA
  have Acl : IsClosed A := hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have Ane : A.Nonempty := ⟨s, right_mem_Icc.2 has, hs⟩
  have Abd : BddBelow A := ⟨a, fun x hx => hx.1.1⟩
  have m2 : sInf A ∈ A := Acl.csInf_mem Ane Abd
  set t2 := sInf A with ht2
  have a2 : a ≤ t2 := m2.1.1
  have e2 : φ t2 = K * g := by
    refine le_antisymm ?_ m2.2
    have iv := intermediate_value_Icc a2 (hφ.mono (Icc_subset_Icc le_rfl m2.1.2))
    have : K * g ∈ Icc (φ a) (φ t2) := ⟨by rw [ha]; exact gK, m2.2⟩
    obtain ⟨c, hc, ec⟩ := iv this
    have cA : c ∈ A := ⟨⟨hc.1, hc.2.trans m2.1.2⟩, ec.ge⟩
    have : c = t2 := le_antisymm hc.2 (csInf_le Abd cA)
    rw [this] at ec; exact ec.le
  have below : ∀ t ∈ Icc a t2, φ t ≤ K * g := by
    intro t ht
    by_contra c
    have c' := (not_le.1 c)
    have tA : t ∈ A := ⟨⟨ht.1, ht.2.trans m2.1.2⟩, c'.le⟩
    have : t = t2 := le_antisymm ht.2 (csInf_le Abd tA)
    rw [this, e2] at c'; exact lt_irrefl _ c'
  set B : Set ℝ := Icc a t2 ∩ φ ⁻¹' Iic g with hB
  have Bcl : IsClosed B :=
    (hφ.mono (Icc_subset_Icc le_rfl m2.1.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have Bne : B.Nonempty := ⟨a, left_mem_Icc.2 a2, ha.le⟩
  have Bbd : BddAbove B := ⟨t2, fun x hx => hx.1.2⟩
  have m1 : sSup B ∈ B := Bcl.csSup_mem Bne Bbd
  set t1 := sSup B with ht1
  have a1 : a ≤ t1 := m1.1.1
  have t12 : t1 ≤ t2 := m1.1.2
  have e1 : φ t1 = g := by
    refine le_antisymm m1.2 ?_
    have iv := intermediate_value_Icc t12 (hφ.mono (Icc_subset_Icc a1 m2.1.2))
    have : g ∈ Icc (φ t1) (φ t2) := ⟨m1.2, by rw [e2]; exact gK⟩
    obtain ⟨c, hc, ec⟩ := iv this
    have cB : c ∈ B := ⟨⟨a1.trans hc.1, hc.2⟩, ec.le⟩
    have : c = t1 := le_antisymm (le_csSup Bbd cB) hc.1
    rw [this] at ec; exact ec.ge
  refine ⟨t1, t2, a1, t12, m2.1.2, e1, e2, fun t ht => ⟨?_, below t ⟨a1.trans ht.1, ht.2⟩⟩⟩
  by_contra c
  have c' := not_le.1 c
  have tB : t ∈ B := ⟨⟨a1.trans ht.1, ht.2⟩, c'.le⟩
  have : t = t1 := le_antisymm (le_csSup Bbd tB) ht.1
  rw [this, e1] at c'; exact lt_irrefl _ c'

#print axioms low_leg_bound
#print axioms high_balance
#print axioms growth_needs_high_self
#print axioms amplification_needs_high_self
#print axioms duration_le
#print axioms high_persists
#print axioms duration_ge
#print axioms first_times

end

end Jacobs.Geometry.HighSelf
