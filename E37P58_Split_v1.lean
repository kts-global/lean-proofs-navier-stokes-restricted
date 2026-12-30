import E37P58_Lady_v1
import E37P31_Region_v2
import E37P35_Planar2D_v2
import E37P26_Agmon_v2

set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic Jacobs.Geometry.Lady Jacobs.Geometry.Agmon
open Jacobs.Geometry.Duration (Planar pj hs_mono)
open Jacobs.Geometry.Near (wp)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Fluct

def mn (j : Fin 3) (f : Field) : Field := fun k a => if k j = 0 then f k a else 0

def fl (j : Fin 3) (f : Field) : Field := fun k a => if k j = 0 then 0 else f k a

structure Good (f : Field) : Prop where
  h4 : InHs 4 f
  d : DivFree f
  r : IsRealField f
  z : f 0 = 0

variable {f h : Field}

lemma mn_le (j : Fin 3) (f : Field) (k : Mode) (a : Fin 3) : ‖mn j f k a‖ ≤ ‖f k a‖ := by
  unfold mn; split_ifs <;> simp
lemma fl_le (j : Fin 3) (f : Field) (k : Mode) (a : Fin 3) : ‖fl j f k a‖ ≤ ‖f k a‖ := by
  unfold fl; split_ifs <;> simp

lemma neg_zero_iff (k : Mode) (j : Fin 3) : (-k) j = 0 ↔ k j = 0 := by simp

lemma good_mn (G : Good f) (j : Fin 3) : Good (mn j f) := by
  refine ⟨(hs_mono (mn_le j f) G.h4).1, fun k => ?_, fun k i => ?_, ?_⟩
  · by_cases h : k j = 0
    · simpa [mn, h] using G.d k
    · simp [mn, h]
  · by_cases h : k j = 0
    · simp only [mn, neg_zero_iff, h, if_true]; exact G.r k i
    · simp [mn, h]
  · funext a; simp [mn, G.z]

lemma good_fl (G : Good f) (j : Fin 3) : Good (fl j f) := by
  refine ⟨(hs_mono (fl_le j f) G.h4).1, fun k => ?_, fun k i => ?_, ?_⟩
  · by_cases h : k j = 0
    · simp [fl, h]
    · simpa [fl, h] using G.d k
  · by_cases h : k j = 0
    · simp [fl, h]
    · simp only [fl, neg_zero_iff, h, if_false]; exact G.r k i
  · funext a; simp [fl, G.z]

lemma i3 (G : Good f) : InHs 3 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) G.h4
lemma i2 (G : Good f) : InHs 2 f := OpenObligations.Torus.Smooth.inHs_mono (by norm_num) G.h4

lemma Sm_add {g g1 g2 : Field} (A : InHs 3 g) (B : InHs 3 g1) (C : InHs 3 g2)
    (e : ∀ k a, g k a = g1 k a + g2 k a) (i l : Fin 3) (p : R3) : Sm g i l p = Sm g1 i l p + Sm g2 i l p := by
  rw [Sm_eq A, Sm_eq B, Sm_eq C, ← Complex.add_re]
  congr 1
  unfold ser
  rw [← Summable.tsum_add (summ_ser (summ_sco B i l) p).of_norm (summ_ser (summ_sco C i l) p).of_norm]
  refine tsum_congr fun n => ?_
  have : sco g i l n = sco g1 i l n + sco g2 i l n := by
    unfold sco dF; rw [e n l, e n i]; ring
  rw [this]; ring

lemma mn_fl (j : Fin 3) (f : Field) (k : Mode) (a : Fin 3) : f k a = mn j f k a + fl j f k a := by
  unfold mn fl; split_ifs <;> simp

def ev (j : Fin 3) (p : R3) : R3 :=
  if j = 0 then (p.2.2, p.1, p.2.1) else if j = 1 then (p.1, p.2.2, p.2.1) else p

def d1 (j : Fin 3) : Fin 3 := if j = 0 then 1 else 0
def d2 (j : Fin 3) : Fin 3 := if j = 2 then 1 else 2

lemma cont_ev (j : Fin 3) : Continuous (ev j) := by
  unfold ev
  split_ifs
  · exact (continuous_snd.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  · exact continuous_fst.prodMk ((continuous_snd.comp continuous_snd).prodMk (continuous_fst.comp continuous_snd))
  · exact continuous_id

lemma inv_ev (j : Fin 3) (F : R3 → ℝ) (c : Continuous F) : ∫ p, F (ev j p) ∂box = ∫ p, F p ∂box := by
  have cF : Continuous fun p => F (ev j p) := c.comp (cont_ev j)
  rw [box_iter _ cF, box_iter _ c]
  fin_cases j
  · show ∫ a, ∫ b, ∫ c, F (c, a, b) ∂Periodic.unit ∂Periodic.unit ∂Periodic.unit = _
    have s1 : ∀ a : ℝ, ∫ b, ∫ c, F (c, a, b) ∂Periodic.unit ∂Periodic.unit
        = ∫ c, ∫ b, F (c, a, b) ∂Periodic.unit ∂Periodic.unit := fun a =>
      swap2 (fun b c => F (c, a, b)) (c.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)))
    rw [integral_congr_ae (Eventually.of_forall s1)]
    refine swap2 (fun a c => ∫ b, F (c, a, b) ∂Periodic.unit) ?_
    exact cont_int (fun (q : ℝ × ℝ) b => F (q.2, q.1, b)) (c.comp ((continuous_snd.comp continuous_fst).prodMk
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  · show ∫ a, ∫ b, ∫ c, F (a, c, b) ∂Periodic.unit ∂Periodic.unit ∂Periodic.unit = _
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    exact swap2 (fun b c => F (a, c, b)) (c.comp (continuous_const.prodMk (continuous_snd.prodMk continuous_fst)))
  · rfl

lemma deriv_a (j : Fin 3) (G : Good h) (i l : Fin 3) (a b c : ℝ) :
    HasDerivAt (fun t => Sm h i l (ev j (t, b, c))) (Sm (dF (d1 j) h) i l (ev j (a, b, c))) a := by
  fin_cases j
  · exact hasDeriv_S2 G.h4 i l c a b
  · exact hasDeriv_S1 G.h4 i l a c b
  · exact hasDeriv_S1 G.h4 i l a b c

lemma deriv_b (j : Fin 3) (G : Good h) (i l : Fin 3) (a b c : ℝ) :
    HasDerivAt (fun t => Sm h i l (ev j (a, t, c))) (Sm (dF (d2 j) h) i l (ev j (a, b, c))) b := by
  fin_cases j
  · exact hasDeriv_S3 G.h4 i l c a b
  · exact hasDeriv_S3 G.h4 i l a c b
  · exact hasDeriv_S2 G.h4 i l a b c

lemma per_a (j : Fin 3) (G : Good h) (i l : Fin 3) (b c : ℝ) :
    Function.Periodic (fun t => Sm h i l (ev j (t, b, c))) 1 := by
  fin_cases j
  · exact per_S2 G.h4 i l c b
  · exact per_S1 G.h4 i l c b
  · exact per_S1 G.h4 i l b c

lemma per_b (j : Fin 3) (G : Good h) (i l : Fin 3) (a c : ℝ) :
    Function.Periodic (fun t => Sm h i l (ev j (a, t, c))) 1 := by
  fin_cases j
  · exact per_S3 G.h4 i l c a
  · exact per_S3 G.h4 i l a c
  · exact per_S2 G.h4 i l a c

def Ssq (h : Field) (p : R3) : ℝ := ∑ q : Fin 3 × Fin 3, Sm h q.1 q.2 p ^ 2

lemma cont_Ssq (G : Good h) : Continuous (Ssq h) :=
  continuous_finsetSum _ fun q _ => (cont_Sm G.h4 q.1 q.2).pow 2

lemma Ssq_nn (h : Field) (p : R3) : 0 ≤ Ssq h p := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma int_Ssq (G : Good h) : ∫ p, Ssq h p ∂box = gradSq h / 2 := by
  unfold Ssq
  have a : ∀ q ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), Integrable (fun p => Sm h q.1 q.2 p ^ 2) box :=
    fun q _ => integrable_box _ ((cont_Sm G.h4 q.1 q.2).pow 2)
  rw [integral_finsetSum _ a, Fintype.sum_prod_type]
  exact grad_strain (i3 G) G.d G.r

lemma int_Ssq_dF (G : Good h) (v w : Fin 3) (ne : v ≠ w) :
    (∫ p, Ssq (dF v h) p ∂box) + ∫ p, Ssq (dF w h) p ∂box ≤ lapSq h / 2 := by
  have e : ∀ u : Fin 3, ∫ p, Ssq (dF u h) p ∂box = ∑ i, ∑ l, ∫ p, Sm (dF u h) i l p ^ 2 ∂box := fun u => by
    unfold Ssq
    have a : ∀ q ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), Integrable (fun p => Sm (dF u h) q.1 q.2 p ^ 2) box :=
      fun q _ => integrable_box _ ((cont_Sm_dF G.h4 u q.1 q.2).pow 2)
    rw [integral_finsetSum _ a, Fintype.sum_prod_type]
  have nn : ∀ u : Fin 3, 0 ≤ ∫ p, Ssq (dF u h) p ∂box := fun u => integral_nonneg fun p => Ssq_nn _ _
  have tot : ∑ u, ∫ p, Ssq (dF u h) p ∂box = lapSq h / 2 := by
    rw [Finset.sum_congr rfl fun u _ => e u]
    exact lap_strain G.h4 G.d G.r
  rw [← tot, ← Finset.sum_pair (f := fun u => ∫ p, Ssq (dF u h) p ∂box) ne]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun u _ _ => nn u

lemma key (j : Fin 3) (G : Good h) (w : R3 → ℝ) (cw : Continuous w)
    (ind : ∀ a b c, w (ev j (a, b, c)) = w (ev j (a, b, 0))) :
    (∫ p, w p * Ssq h p ∂box) ^ 2 ≤ (∫ p, w p ^ 2 ∂box) * (5 / 8 * gradSq h * lapSq h) := by
  set g : Fin 3 × Fin 3 → R3 → ℝ := fun q p => Sm h q.1 q.2 (ev j p) with hg
  set g1 : Fin 3 × Fin 3 → R3 → ℝ := fun q p => Sm (dF (d1 j) h) q.1 q.2 (ev j p) with hg1
  set g2 : Fin 3 × Fin 3 → R3 → ℝ := fun q p => Sm (dF (d2 j) h) q.1 q.2 (ev j p) with hg2
  have F : Fam g g1 g2 := by
    refine ⟨fun q => (cont_Sm G.h4 _ _).comp (cont_ev j), fun q => (cont_Sm_dF G.h4 _ _ _).comp (cont_ev j),
      fun q => (cont_Sm_dF G.h4 _ _ _).comp (cont_ev j), fun q a b c => deriv_a j G _ _ a b c,
      fun q a b c => deriv_b j G _ _ a b c, fun q b c => per_a j G _ _ b c, fun q a c => per_b j G _ _ a c⟩
  have A : ∫ p, sq g p ∂box = gradSq h / 2 := by
    have : (fun p => sq g p) = fun p => Ssq h (ev j p) := rfl
    rw [show (∫ p, sq g p ∂box) = ∫ p, Ssq h (ev j p) ∂box from rfl, inv_ev j _ (cont_Ssq G), int_Ssq G]
  have cd : ∀ v : Fin 3, Continuous (Ssq (dF v h)) := fun v =>
    continuous_finsetSum _ fun q _ => (cont_Sm_dF G.h4 v q.1 q.2).pow 2
  have B1 : ∫ p, sq g1 p ∂box = ∫ p, Ssq (dF (d1 j) h) p ∂box := inv_ev j _ (cd _)
  have B2 : ∫ p, sq g2 p ∂box = ∫ p, Ssq (dF (d2 j) h) p ∂box := inv_ev j _ (cd _)
  have ne : d1 j ≠ d2 j := by fin_cases j <;> decide
  have P : 4 * π ^ 2 * ∫ p, sq g p ∂box ≤ lapSq h / 2 := by
    rw [A]; have := grad_le_lap (i2 G); nlinarith
  have S : (∫ p, sq g1 p ∂box) + ∫ p, sq g2 p ∂box ≤ lapSq h / 2 := by
    rw [B1, B2]; exact int_Ssq_dF G _ _ ne
  have L := lady F (lapSq h / 2) P S
  rw [A] at L
  have cP := cont_Phi (g := g) F.c
  set w0 : ℝ × ℝ → ℝ := fun q => w (ev j (q.1, q.2, 0)) with hw0
  have cw0 : Continuous w0 := cw.comp ((cont_ev j).comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)))
  have cW : Continuous fun p => w (ev j p) := cw.comp (cont_ev j)
  have cprod : Continuous fun p => w p * Ssq h p := cw.mul (cont_Ssq G)
  have e1 : ∫ p, w p * Ssq h p ∂box = ∫ q, w0 q * Phi g q.1 q.2 ∂(Periodic.unit.prod Periodic.unit) := by
    have i : Integrable (fun q : ℝ × ℝ => w0 q * Phi g q.1 q.2) (Periodic.unit.prod Periodic.unit) := int2 _ (cw0.mul cP)
    rw [← inv_ev j _ cprod, box_iter (fun p => w (ev j p) * Ssq h (ev j p)) (cprod.comp (cont_ev j)), integral_prod _ i]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    show ∫ c, w (ev j (a, b, c)) * Ssq h (ev j (a, b, c)) ∂Periodic.unit = w0 (a, b) * Phi g a b
    unfold Phi
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun c => ?_)
    show w (ev j (a, b, c)) * Ssq h (ev j (a, b, c)) = w (ev j (a, b, 0)) * sq g (a, b, c)
    rw [ind a b c]; rfl
  have e2 : ∫ q, w0 q ^ 2 ∂(Periodic.unit.prod Periodic.unit) = ∫ p, w p ^ 2 ∂box := by
    have i : Integrable (fun q : ℝ × ℝ => w0 q ^ 2) (Periodic.unit.prod Periodic.unit) := int2 _ (cw0.pow 2)
    have c2 : Continuous fun p => w p ^ 2 := cw.pow 2
    rw [← inv_ev j _ c2, box_iter (fun p => w (ev j p) ^ 2) (c2.comp (cont_ev j)), integral_prod _ i]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    show w0 (a, b) ^ 2 = ∫ c, w (ev j (a, b, c)) ^ 2 ∂Periodic.unit
    have : (fun c => w (ev j (a, b, c)) ^ 2) = fun _ => w0 (a, b) ^ 2 := funext fun c => by rw [ind a b c]
    rw [this, integral_const]; simp [Periodic.unit]
  have e3 : ∫ q, Phi g q.1 q.2 ^ 2 ∂(Periodic.unit.prod Periodic.unit)
      = ∫ x, ∫ y, Phi g x y ^ 2 ∂Periodic.unit ∂Periodic.unit :=
    integral_prod _ (int2 (fun q => Phi g q.1 q.2 ^ 2) (cP.pow 2))
  have C := cs (μ := Periodic.unit.prod Periodic.unit) w0 (fun q => Phi g q.1 q.2)
    (int2 _ (cw0.pow 2)) (int2 _ (cP.pow 2)) (int2 _ (cw0.mul cP))
  rw [← e1, e2, e3] at C
  refine C.trans (mul_le_mul_of_nonneg_left (L.trans (le_of_eq (by ring))) (integral_nonneg fun p => sq_nonneg _))

def T3 (M B C : Fin 3 → Fin 3 → ℝ) : ℝ := ∑ i, ∑ l, M i l * ∑ m, B l m * C m i

lemma T3_le (M B : Fin 3 → Fin 3 → ℝ) :
    |T3 M B B| ≤ Real.sqrt (∑ q : Fin 3 × Fin 3, M q.1 q.2 ^ 2) * ∑ q : Fin 3 × Fin 3, B q.1 q.2 ^ 2 := by
  set N : ℝ := ∑ q : Fin 3 × Fin 3, M q.1 q.2 ^ 2 with hN
  set K : ℝ := ∑ q : Fin 3 × Fin 3, B q.1 q.2 ^ 2 with hK
  have N0 : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have K0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : T3 M B B = ∑ q : Fin 3 × Fin 3, M q.1 q.2 * ∑ m, B q.2 m * B m q.1 := by
    unfold T3; rw [Fintype.sum_prod_type]
  have c1 : (T3 M B B) ^ 2 ≤ N * ∑ q : Fin 3 × Fin 3, (∑ m, B q.2 m * B m q.1) ^ 2 := by
    rw [e]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have c2 : ∑ q : Fin 3 × Fin 3, (∑ m, B q.2 m * B m q.1) ^ 2 ≤ K ^ 2 := by
    have one : ∀ q : Fin 3 × Fin 3, (∑ m, B q.2 m * B m q.1) ^ 2 ≤ (∑ m, B q.2 m ^ 2) * ∑ m, B m q.1 ^ 2 :=
      fun q => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    refine (Finset.sum_le_sum fun q _ => one q).trans (le_of_eq ?_)
    rw [hK]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
    ring
  have c3 : (T3 M B B) ^ 2 ≤ (Real.sqrt N * K) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt N0]
    exact c1.trans (mul_le_mul_of_nonneg_left c2 N0)
  exact abs_le_of_sq_le_sq c3 (mul_nonneg (Real.sqrt_nonneg _) K0)

lemma det_split (M B : Matrix (Fin 3) (Fin 3) ℝ) (sM : ∀ i l, M i l = M l i) (sB : ∀ i l, B i l = B l i)
    (tM : M 0 0 + M 1 1 + M 2 2 = 0) (tB : B 0 0 + B 1 1 + B 2 2 = 0) :
    (M + B).det = M.det + B.det + T3 B M M + T3 M B B := by
  have m2 : M 2 2 = -(M 0 0) - M 1 1 := by linarith
  have b2 : B 2 2 = -(B 0 0) - B 1 1 := by linarith
  unfold T3
  simp only [Matrix.det_fin_three, Matrix.add_apply, Fin.sum_univ_three]
  rw [sM 1 0, sM 2 0, sM 2 1, sB 1 0, sB 2 0, sB 2 1, m2, b2]
  ring

lemma det_cube (M : Matrix (Fin 3) (Fin 3) ℝ) (sM : ∀ i l, M i l = M l i) (tM : M 0 0 + M 1 1 + M 2 2 = 0) :
    M.det = (1/3) * T3 M M M := by
  have m2 : M 2 2 = -(M 0 0) - M 1 1 := by linarith
  unfold T3
  simp only [Matrix.det_fin_three, Fin.sum_univ_three]
  rw [sM 1 0, sM 2 0, sM 2 1, m2]
  ring

def mat (h : Field) (p : R3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i l => Sm h i l p

lemma mat_sym (h : Field) (p : R3) (i l : Fin 3) : mat h p i l = mat h p l i := by
  show Sm h i l p = Sm h l i p
  unfold Sm; ring

lemma mat_tr (G : Good h) (p : R3) : mat h p 0 0 + mat h p 1 1 + mat h p 2 2 = 0 := by
  have := trace_Sm (i3 G) G.d p
  rw [Fin.sum_univ_three] at this
  exact this

lemma cont_T3 {a b c : Field} (A : Good a) (B : Good b) (C : Good c) :
    Continuous fun p => T3 (mat a p) (mat b p) (mat c p) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun l _ =>
    (cont_Sm A.h4 i l).mul (continuous_finsetSum _ fun m _ => (cont_Sm B.h4 l m).mul (cont_Sm C.h4 m i))

lemma cont_det (G : Good h) : Continuous fun p => (mat h p).det := by
  have : Continuous (mat h) := continuous_matrix fun i l => cont_Sm G.h4 i l
  exact this.matrix_det

lemma stretch_det (G : Good h) : stretching h = -4 * ∫ p, (mat h p).det ∂box :=
  stretching_eq_det (i3 G) G.d G.r

lemma ec_dir (j : Fin 3) (n : Mode) (h : n j = 0) (a b c : ℝ) : ec n (ev j (a, b, c)) = ec n (ev j (a, b, 0)) := by
  fin_cases j <;> simp_all [ev, ec, wv]

lemma int_ec_dir (j : Fin 3) (n : Mode) (h : n j ≠ 0) (a b : ℝ) : ∫ c, ec n (ev j (a, b, c)) ∂Periodic.unit = 0 := by
  fin_cases j
  · have e : (fun c => ec n (ev 0 (a, b, c))) = fun c => wv (n 0) c * (wv (n 1) a * wv (n 2) b) := rfl
    show ∫ c, ec n (ev 0 (a, b, c)) ∂Periodic.unit = 0
    have h0 : n 0 ≠ 0 := h
    rw [e, integral_mul_const, int_wv, if_neg h0, zero_mul]
  · have e : (fun c => ec n (ev 1 (a, b, c))) = fun c => wv (n 0) a * (wv (n 1) c * wv (n 2) b) := rfl
    show ∫ c, ec n (ev 1 (a, b, c)) ∂Periodic.unit = 0
    have h1 : n 1 ≠ 0 := h
    rw [e, integral_const_mul, integral_mul_const, int_wv, if_neg h1, zero_mul, mul_zero]
  · have e : (fun c => ec n (ev 2 (a, b, c))) = fun c => wv (n 0) a * (wv (n 1) b * wv (n 2) c) := rfl
    show ∫ c, ec n (ev 2 (a, b, c)) ∂Periodic.unit = 0
    have h2 : n 2 ≠ 0 := h
    rw [e, integral_const_mul, integral_const_mul, int_wv, if_neg h2, mul_zero, mul_zero]

lemma sco_mn (j : Fin 3) (f : Field) (i l : Fin 3) (n : Mode) (h : n j ≠ 0) : sco (mn j f) i l n = 0 := by
  simp [sco, dF, mn, h]
lemma sco_fl (j : Fin 3) (f : Field) (i l : Fin 3) (n : Mode) (h : n j = 0) : sco (fl j f) i l n = 0 := by
  simp [sco, dF, fl, h]

lemma Sm_mean_ind (j : Fin 3) (G : Good f) (i l : Fin 3) (a b c : ℝ) :
    Sm (mn j f) i l (ev j (a, b, c)) = Sm (mn j f) i l (ev j (a, b, 0)) := by
  rw [Sm_eq (i3 (good_mn G j)), Sm_eq (i3 (good_mn G j))]
  congr 1
  unfold ser
  refine tsum_congr fun n => ?_
  by_cases h : n j = 0
  · rw [ec_dir j n h a b c]
  · rw [sco_mn j f i l n h, zero_mul, zero_mul]

lemma int_Sm_fl (j : Fin 3) (G : Good f) (i l : Fin 3) (a b : ℝ) :
    ∫ c, Sm (fl j f) i l (ev j (a, b, c)) ∂Periodic.unit = 0 := by
  have F := good_fl G j
  have s := summ_sco (i3 F) i l
  have cev : Continuous fun c : ℝ => ev j (a, b, c) :=
    (cont_ev j).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  have cs' : Continuous fun c => ser (sco (fl j f) i l) (ev j (a, b, c)) := (cont_ser s).comp cev
  have z : ∫ c, ser (sco (fl j f) i l) (ev j (a, b, c)) ∂Periodic.unit = 0 := by
    have ig : ∀ n, Integrable (fun c => sco (fl j f) i l n * ec n (ev j (a, b, c))) Periodic.unit := fun n =>
      (continuous_const.mul ((cont_ec n).comp cev)).integrableOn_Icc
    have sn : Summable fun n => ∫ c, ‖sco (fl j f) i l n * ec n (ev j (a, b, c))‖ ∂Periodic.unit := by
      refine s.congr fun n => ?_
      simp [norm_ec, Periodic.unit]
    unfold ser
    rw [← integral_tsum_of_summable_integral_norm ig sn]
    refine (tsum_congr fun n => ?_).trans tsum_zero
    rw [integral_const_mul]
    by_cases h : n j = 0
    · rw [sco_fl j f i l n h, zero_mul]
    · rw [int_ec_dir j n h, mul_zero]
  have e : (fun c => Sm (fl j f) i l (ev j (a, b, c))) = fun c => (ser (sco (fl j f) i l) (ev j (a, b, c))).re :=
    funext fun c => Sm_eq (i3 F) i l _
  have ig : Integrable (fun c => ser (sco (fl j f) i l) (ev j (a, b, c))) Periodic.unit := cs'.integrableOn_Icc
  have r := Complex.reCLM.integral_comp_comm ig
  simp only [Complex.reCLM_apply] at r
  rw [e, r, z, Complex.zero_re]

lemma int_linear (j : Fin 3) (G : Good f) :
    ∫ p, T3 (mat (fl j f) p) (mat (mn j f) p) (mat (mn j f) p) ∂box = 0 := by
  have M := good_mn G j
  have F := good_fl G j
  have c := cont_T3 F M M
  rw [← inv_ev j _ c, box_iter (fun p => T3 (mat (fl j f) (ev j p)) (mat (mn j f) (ev j p)) (mat (mn j f) (ev j p))) (c.comp (cont_ev j))]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
  refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
  show ∫ c, T3 (mat (fl j f) (ev j (a, b, c))) (mat (mn j f) (ev j (a, b, c))) (mat (mn j f) (ev j (a, b, c)))
      ∂Periodic.unit = 0
  set N : Fin 3 → Fin 3 → ℝ := fun l i => ∑ m, Sm (mn j f) l m (ev j (a, b, 0)) * Sm (mn j f) m i (ev j (a, b, 0))
    with hN
  have e : (fun c => T3 (mat (fl j f) (ev j (a, b, c))) (mat (mn j f) (ev j (a, b, c))) (mat (mn j f) (ev j (a, b, c))))
      = fun c => ∑ i, ∑ l, Sm (fl j f) i l (ev j (a, b, c)) * N l i := by
    funext c
    unfold T3 mat
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [hN, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun m _ => by rw [Sm_mean_ind j G l m a b c, Sm_mean_ind j G m i a b c]
  have cS : ∀ i l, Continuous fun c => Sm (fl j f) i l (ev j (a, b, c)) := fun i l =>
    (cont_Sm F.h4 i l).comp ((cont_ev j).comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have ig : ∀ i l, Integrable (fun c => Sm (fl j f) i l (ev j (a, b, c)) * N l i) Periodic.unit := fun i l =>
    ((cS i l).mul continuous_const).integrableOn_Icc
  rw [e, integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun l _ => ig i l)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ (fun l _ => ig i l)]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [integral_mul_const, int_Sm_fl j G i l a b, zero_mul]

theorem stretching_split (j : Fin 3) (G : Good f) :
    stretching f = stretching (mn j f) + stretching (fl j f)
      - 4 * ∫ p, T3 (mat (mn j f) p) (mat (fl j f) p) (mat (fl j f) p) ∂box := by
  have M := good_mn G j
  have F := good_fl G j
  have pt : ∀ p, (mat f p).det = (mat (mn j f) p).det + (mat (fl j f) p).det
      + T3 (mat (fl j f) p) (mat (mn j f) p) (mat (mn j f) p)
      + T3 (mat (mn j f) p) (mat (fl j f) p) (mat (fl j f) p) := by
    intro p
    have e : mat f p = mat (mn j f) p + mat (fl j f) p := by
      ext i l
      exact Sm_add (i3 G) (i3 M) (i3 F) (mn_fl j f) i l p
    rw [e]
    exact det_split _ _ (mat_sym _ p) (mat_sym _ p) (mat_tr M p) (mat_tr F p)
  have a1 : Integrable (fun p => (mat (mn j f) p).det) box := integrable_box _ (cont_det M)
  have a2 : Integrable (fun p => (mat (fl j f) p).det) box := integrable_box _ (cont_det F)
  have a3 : Integrable (fun p => T3 (mat (fl j f) p) (mat (mn j f) p) (mat (mn j f) p)) box :=
    integrable_box _ (cont_T3 F M M)
  have a4 : Integrable (fun p => T3 (mat (mn j f) p) (mat (fl j f) p) (mat (fl j f) p)) box :=
    integrable_box _ (cont_T3 M F F)
  have a12 : Integrable (fun p => (mat (mn j f) p).det + (mat (fl j f) p).det) box := a1.add a2
  have a123 : Integrable (fun p => (mat (mn j f) p).det + (mat (fl j f) p).det
      + T3 (mat (fl j f) p) (mat (mn j f) p) (mat (mn j f) p)) box := a12.add a3
  rw [stretch_det G, stretch_det M, stretch_det F, integral_congr_ae (Eventually.of_forall pt),
    integral_add a123 a4, integral_add a12 a3, integral_add a1 a2, int_linear j G]
  ring

lemma grad_split (j : Fin 3) (G : Good f) : gradSq f = gradSq (mn j f) + gradSq (fl j f) := by
  unfold gradSq
  rw [← (summable_grad (i2 (good_mn G j))).tsum_add (summable_grad (i2 (good_fl G j)))]
  refine tsum_congr fun k => ?_
  have : modeE f k = modeE (mn j f) k + modeE (fl j f) k := by
    unfold modeE
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : k j = 0 <;> simp [mn, fl, h]
  rw [this]; ring

lemma lap_split (j : Fin 3) (G : Good f) : lapSq f = lapSq (mn j f) + lapSq (fl j f) := by
  unfold lapSq
  rw [← (Jacobs.Geometry.Near.summable_lap (i2 (good_mn G j))).tsum_add (Jacobs.Geometry.Near.summable_lap (i2 (good_fl G j)))]
  refine tsum_congr fun k => ?_
  have : modeE f k = modeE (mn j f) k + modeE (fl j f) k := by
    unfold modeE
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : k j = 0 <;> simp [mn, fl, h]
  rw [this]; ring

lemma gnn (f : Field) : 0 ≤ gradSq f := Jacobs.Geometry.Near.gradSq_nonneg' f
lemma lnn (f : Field) : 0 ≤ lapSq f := Jacobs.Geometry.Near.lapSq_nonneg' f

lemma mean_term (j : Fin 3) (G : Good f) (H : Good h) :
    (∫ p, T3 (mat (mn j f) p) (mat h p) (mat h p) ∂box) ^ 2
      ≤ 5 / 16 * gradSq (mn j f) * gradSq h * lapSq h := by
  have M := good_mn G j
  set w : R3 → ℝ := fun p => Real.sqrt (Ssq (mn j f) p) with hw
  have cw : Continuous w := (cont_Ssq M).sqrt
  have ind : ∀ a b c, w (ev j (a, b, c)) = w (ev j (a, b, 0)) := fun a b c => by
    simp only [hw, Ssq]
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [Sm_mean_ind j G q.1 q.2 a b c]
  have K := key j H w cw ind
  have w2 : ∫ p, w p ^ 2 ∂box = gradSq (mn j f) / 2 := by
    rw [show (fun p => w p ^ 2) = Ssq (mn j f) from funext fun p => Real.sq_sqrt (Ssq_nn _ _), int_Ssq M]
  have ab : |∫ p, T3 (mat (mn j f) p) (mat h p) (mat h p) ∂box| ≤ ∫ p, w p * Ssq h p ∂box := by
    refine abs_integral_le_integral_abs.trans ?_
    refine integral_mono (integrable_box _ (cont_T3 M H H).abs) (integrable_box _ (cw.mul (cont_Ssq H))) fun p => ?_
    exact T3_le (mat (mn j f) p) (mat h p)
  have n : 0 ≤ ∫ p, w p * Ssq h p ∂box :=
    integral_nonneg fun p => mul_nonneg (Real.sqrt_nonneg _) (Ssq_nn _ _)
  have := pow_le_pow_left₀ (abs_nonneg _) ab 2
  rw [sq_abs] at this
  refine this.trans (K.trans (le_of_eq ?_))
  rw [w2]; ring

theorem stretching_minus_fluct (j : Fin 3) (G : Good f) :
    (stretching f - stretching (fl j f)) ^ 2 ≤ 5 * gradSq (mn j f) * gradSq f * lapSq f := by
  have M := good_mn G j
  have F := good_fl G j
  have A := mean_term j G M
  have B := mean_term j G F
  have eS : stretching (mn j f) = -(4/3) * ∫ p, T3 (mat (mn j f) p) (mat (mn j f) p) (mat (mn j f) p) ∂box := by
    rw [stretch_det M,
      integral_congr_ae (Eventually.of_forall fun p => det_cube (mat (mn j f) p) (mat_sym _ p) (mat_tr M p)),
      integral_const_mul]
    ring
  have split := stretching_split j G
  have gs := grad_split j G
  have ls := lap_split j G
  set gm := gradSq (mn j f) with hgm
  set gf := gradSq (fl j f) with hgf
  set hm := lapSq (mn j f) with hhm
  set hf := lapSq (fl j f) with hhf
  have gm0 : 0 ≤ gm := gnn _
  have gf0 : 0 ≤ gf := gnn _
  have hm0 : 0 ≤ hm := lnn _
  have hf0 : 0 ≤ hf := lnn _
  set X := ∫ p, T3 (mat (mn j f) p) (mat (mn j f) p) (mat (mn j f) p) ∂box with hX
  set Y := ∫ p, T3 (mat (mn j f) p) (mat (fl j f) p) (mat (fl j f) p) ∂box with hY
  have e : stretching f - stretching (fl j f) = -(4/3) * X - 4 * Y := by
    rw [split, eS]; ring
  set a := Real.sqrt (gm * hm) with ha
  set b := Real.sqrt (gf * hf) with hb
  set s := Real.sqrt (5 * gm) with hs
  have a2 : a ^ 2 = gm * hm := Real.sq_sqrt (mul_nonneg gm0 hm0)
  have b2 : b ^ 2 = gf * hf := Real.sq_sqrt (mul_nonneg gf0 hf0)
  have s2 : s ^ 2 = 5 * gm := Real.sq_sqrt (mul_nonneg (by norm_num) gm0)
  have a0 : 0 ≤ a := Real.sqrt_nonneg _
  have b0 : 0 ≤ b := Real.sqrt_nonneg _
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have Xb : |(4/3) * X| ≤ s * a / 3 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : (s * a / 3) ^ 2 = 5 * gm * (gm * hm) / 9 := by rw [div_pow, mul_pow, s2, a2]; ring
    rw [this]; nlinarith
  have Yb : |4 * Y| ≤ s * b := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : (s * b) ^ 2 = 5 * gm * (gf * hf) := by rw [mul_pow, s2, b2]
    rw [this]; nlinarith
  have tri : |stretching f - stretching (fl j f)| ≤ s * (a / 3 + b) := by
    rw [e]
    have h1 := abs_le.1 Xb
    have h2 := abs_le.1 Yb
    rw [abs_le]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  have cs2 : (a / 3 + b) ^ 2 ≤ (gm + gf) * (hm + hf) := by
    have h1 : (a * b) ^ 2 ≤ (gm * hf) * (gf * hm) := by rw [mul_pow, a2, b2]; exact le_of_eq (by ring)
    have h2 : 2 * (a * b) ≤ gm * hf + gf * hm := by
      have p := mul_nonneg gm0 hf0
      have q := mul_nonneg gf0 hm0
      have : (2 * (a * b)) ^ 2 ≤ (gm * hf + gf * hm) ^ 2 := by nlinarith [sq_nonneg (gm * hf - gf * hm)]
      exact (le_abs_self _).trans (abs_le_of_sq_le_sq this (add_nonneg p q))
    nlinarith [mul_nonneg gm0 hm0]
  have sq1 := pow_le_pow_left₀ (abs_nonneg _) tri 2
  rw [sq_abs, mul_pow, s2] at sq1
  refine sq1.trans ?_
  rw [gs, ls]
  have := mul_le_mul_of_nonneg_left cs2 (show (0:ℝ) ≤ 5 * gm by positivity)
  linarith

lemma U_zero (g : Field) (i a : Fin 3) (h : ∀ n, dF i g n a = 0) (p : R3) : Jacobs.Geometry.Periodic.U g i a p = 0 := by
  unfold Jacobs.Geometry.Periodic.U ser
  have z : ∀ n, (fun k => dF i g k a) n * ec n p = 0 := fun n => by show dF i g n a * ec n p = 0; rw [h n, zero_mul]
  rw [tsum_congr z, tsum_zero, Complex.zero_re]

lemma good_pj (G : Good f) (pl : Planar f) : Good (pj f) :=
  ⟨(hs_mono (Jacobs.Geometry.Near.pj_le f) G.h4).1, Jacobs.Geometry.Near.div_pj G.d pl,
    Jacobs.Geometry.Near.real_pj G.r, by funext c; simp [Jacobs.Geometry.Duration.pj, G.z]⟩

lemma good_wp (G : Good f) (pl : Planar f) : Good (wp f) := by
  refine ⟨(hs_mono (Jacobs.Geometry.Near.wp_le f) G.h4).1, fun k => ?_, fun k i => ?_, ?_⟩
  · by_cases h : k 2 = 0
    · simp [Fin.sum_univ_three, Jacobs.Geometry.Near.wp, h]
    · simp [Jacobs.Geometry.Near.wp, pl k h]
  · unfold Jacobs.Geometry.Near.wp
    split_ifs
    · exact G.r k i
    · simp
  · funext c; simp [Jacobs.Geometry.Near.wp, G.z]

theorem planar_interp (G : Good f) (pl : Planar f) :
    stretching f ^ 2 ≤ 5 / 8 * gradSq (pj f) * gradSq (wp f) * lapSq (wp f) := by
  have P := good_pj G pl
  have W := good_wp G pl
  have dp : ∀ (i a : Fin 3), (i = 2 ∨ a = 2) → ∀ n, dF i (pj f) n a = 0 := by
    intro i a h n
    rcases h with h | h
    · subst h
      by_cases h2 : n 2 = 0
      · simp [dF, h2]
      · simp [dF, Jacobs.Geometry.Duration.pj, pl n h2]
    · subst h; simp [dF, Jacobs.Geometry.Duration.pj]
  have dw : ∀ (i a : Fin 3), (i = 2 ∨ a ≠ 2) → ∀ n, dF i (wp f) n a = 0 := by
    intro i a h n
    rcases h with h | h
    · subst h
      by_cases h2 : n 2 = 0
      · simp [dF, h2]
      · simp [dF, Jacobs.Geometry.Near.wp, pl n h2]
    · simp [dF, Jacobs.Geometry.Near.wp, h]
  have zp : ∀ (i l : Fin 3), (i = 2 ∨ l = 2) → ∀ p, Sm (pj f) i l p = 0 := by
    intro i l h p
    unfold Sm
    rw [U_zero (pj f) i l (dp i l h) p, U_zero (pj f) l i (dp l i h.symm) p]; ring
  have zw : ∀ (i l : Fin 3), ((i = 2) ↔ (l = 2)) → ∀ p, Sm (wp f) i l p = 0 := by
    intro i l h p
    have h1 : i = 2 ∨ l ≠ 2 := by
      by_cases c : l = 2
      · exact Or.inl (h.2 c)
      · exact Or.inr c
    have h2 : l = 2 ∨ i ≠ 2 := by
      by_cases c : i = 2
      · exact Or.inl (h.1 c)
      · exact Or.inr c
    unfold Sm
    rw [U_zero (wp f) i l (dw i l h1) p, U_zero (wp f) l i (dw l i h2) p]; ring
  have add : ∀ (i l : Fin 3) (p : R3), Sm f i l p = Sm (pj f) i l p + Sm (wp f) i l p := by
    intro i l p
    refine Sm_add (i3 G) (i3 P) (i3 W) (fun k a => ?_) i l p
    by_cases h : a = 2
    · simp [Jacobs.Geometry.Duration.pj, Jacobs.Geometry.Near.wp, h]
    · simp [Jacobs.Geometry.Duration.pj, Jacobs.Geometry.Near.wp, h]
  set w : R3 → ℝ := fun p => Real.sqrt (Ssq (pj f) p / 2) with hw
  have cw : Continuous w := ((cont_Ssq P).div_const 2).sqrt
  have emn : mn 2 (pj f) = pj f := by
    funext k a
    unfold mn
    split_ifs with h
    · rfl
    · simp [Jacobs.Geometry.Duration.pj, pl k h]
  have ind : ∀ a b c, w (ev 2 (a, b, c)) = w (ev 2 (a, b, 0)) := fun a b c => by
    simp only [hw, Ssq]
    congr 2
    refine Finset.sum_congr rfl fun q _ => ?_
    have := Sm_mean_ind 2 P q.1 q.2 a b c
    rw [emn] at this
    rw [this]
  have tr : ∀ p, Sm (pj f) 1 1 p = -Sm (pj f) 0 0 p := fun p => by
    have := mat_tr P p
    change Sm (pj f) 0 0 p + Sm (pj f) 1 1 p + Sm (pj f) 2 2 p = 0 at this
    rw [zp 2 2 (Or.inl rfl) p] at this
    linarith
  have sym : ∀ (g : Field) (i l : Fin 3) (p : R3), Sm g i l p = Sm g l i p := fun g i l p => mat_sym g p i l
  have sP : ∀ p, Ssq (pj f) p = 2 * (Sm (pj f) 0 0 p ^ 2 + Sm (pj f) 0 1 p ^ 2) := by
    intro p
    unfold Ssq
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    rw [zp 0 2 (Or.inr rfl) p, zp 1 2 (Or.inr rfl) p, zp 2 0 (Or.inl rfl) p, zp 2 1 (Or.inl rfl) p,
      zp 2 2 (Or.inl rfl) p, sym (pj f) 1 0 p, tr p]
    ring
  have sW : ∀ p, Ssq (wp f) p = 2 * (Sm (wp f) 0 2 p ^ 2 + Sm (wp f) 1 2 p ^ 2) := by
    intro p
    unfold Ssq
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    rw [zw 0 0 (by decide) p, zw 0 1 (by decide) p, zw 1 0 (by decide) p, zw 1 1 (by decide) p,
      zw 2 2 (by decide) p, sym (wp f) 2 0 p, sym (wp f) 2 1 p]
    ring
  have dt : ∀ p, |(mat f p).det| ≤ w p * (Ssq (wp f) p / 2) := by
    intro p
    set a := Sm (pj f) 0 0 p with ha
    set b := Sm (pj f) 0 1 p with hb
    set c := Sm (wp f) 0 2 p with hc
    set d := Sm (wp f) 1 2 p with hd
    have e : (mat f p).det = a * (c ^ 2 - d ^ 2) + b * (2 * c * d) := by
      rw [Matrix.det_fin_three]
      simp only [mat, Matrix.of_apply, add]
      rw [zp 0 2 (Or.inr rfl) p, zp 1 2 (Or.inr rfl) p, zp 2 0 (Or.inl rfl) p, zp 2 1 (Or.inl rfl) p,
        zp 2 2 (Or.inl rfl) p, zw 0 0 (by decide) p, zw 0 1 (by decide) p, zw 1 0 (by decide) p,
        zw 1 1 (by decide) p, zw 2 2 (by decide) p, sym (pj f) 1 0 p, sym (wp f) 2 0 p, sym (wp f) 2 1 p, tr p]
      rw [← ha, ← hb, ← hc, ← hd]
      ring
    have ew : w p = Real.sqrt (a ^ 2 + b ^ 2) := by
      simp only [hw]; rw [sP p]; congr 1; rw [← ha, ← hb]; ring
    have es : Ssq (wp f) p / 2 = c ^ 2 + d ^ 2 := by rw [sW p, ← hc, ← hd]; ring
    rw [e, ew, es]
    have n : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
    rw [mul_pow, Real.sq_sqrt n]
    nlinarith [sq_nonneg (a * (2 * c * d) - b * (c ^ 2 - d ^ 2))]
  have K := key 2 W w cw ind
  have w2 : ∫ p, w p ^ 2 ∂box = gradSq (pj f) / 4 := by
    have e : (fun p => w p ^ 2) = fun p => (1/2) * Ssq (pj f) p := funext fun p => by
      simp only [hw]; rw [Real.sq_sqrt (div_nonneg (Ssq_nn _ _) (by norm_num))]; ring
    rw [e, integral_const_mul, int_Ssq P]; ring
  have ab : |∫ p, (mat f p).det ∂box| ≤ (∫ p, w p * Ssq (wp f) p ∂box) / 2 := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_div]
    have i : Integrable (fun p => w p * Ssq (wp f) p / 2) box := integrable_box _ ((cw.mul (cont_Ssq W)).div_const 2)
    refine integral_mono (integrable_box _ (cont_det G).abs) i fun p => ?_
    exact (dt p).trans (le_of_eq (by ring))
  have n : 0 ≤ ∫ p, w p * Ssq (wp f) p ∂box :=
    integral_nonneg fun p => mul_nonneg (Real.sqrt_nonneg _) (Ssq_nn _ _)
  have sq1 := pow_le_pow_left₀ (abs_nonneg _) ab 2
  rw [sq_abs] at sq1
  rw [w2] at K
  rw [stretch_det G]
  nlinarith

end Jacobs.Geometry.Fluct
