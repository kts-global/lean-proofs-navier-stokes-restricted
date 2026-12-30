import E37P60_Sharp_v1
import E37P36_Split_v2

set_option linter.all false
set_option maxHeartbeats 1600000

open MeasureTheory Set Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Periodic Jacobs.Geometry.Lady Jacobs.Geometry.Agmon Jacobs.Geometry.Fluct
open Jacobs.Geometry.Slab Jacobs.Geometry.Planes
open Jacobs.Geometry.Transfer
open Jacobs.Geometry.Dissipation (Data)
open Jacobs.Geometry.Supply (good_along dE dG total_nn)
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Selection

open _root_.Classical

variable {u₀ a f : Field} {u U : ℝ → Field} {s ν T : ℝ} {Tstar : ENNReal} {n : Mode}

def OnPlane (n : Mode) (f : Field) : Prop := ∀ k, dot n k ≠ 0 → f k = 0

theorem sol_plane (hs : 3 / 2 < s) (hν : 0 < ν) (hu : MildSolution s ν T u₀ u) (h0 : OnPlane n u₀) :
    ∀ t ∈ Icc (0:ℝ) T, OnPlane n (u t) := by
  intro t ht k hk
  have hm : (((dot n k : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast hk
  set p : Mode → ℂ := fun j =>
    Complex.exp (((π * ((dot n j : ℤ) : ℝ) / ((dot n k : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I) with hp
  have ch : Jacobs.Geometry.Duration.Character p := by
    refine ⟨fun j l => ?_, fun j => Complex.norm_exp_ofReal_mul_I _⟩
    simp only [hp]
    rw [← Complex.exp_add]
    congr 1
    rw [dot_sub]; push_cast; ring
  have pk : p k = -1 := by
    simp only [hp]
    rw [mul_div_assoc, div_self hm, mul_one]
    exact Complex.exp_pi_mul_I
  have same : Jacobs.Geometry.Duration.tw p u₀ = u₀ := by
    funext j b
    by_cases hj : dot n j = 0
    · simp [Jacobs.Geometry.Duration.tw, hp, hj]
    · simp [Jacobs.Geometry.Duration.tw, h0 j hj]
  have m := Jacobs.Geometry.Duration.mild_tw ch hu
  rw [same] at m
  have q := OpenObligations.Torus.Restart.K5_uniqueness s ν T hs hν u₀ u _ hu m t ht
  funext b
  have qa := congrFun (congrFun q k) b
  simp only [Jacobs.Geometry.Duration.tw, pk, neg_one_mul] at qa
  exact self_eq_neg.mp qa

lemma cross_neg_right (x y : Mode) : cross x (-y) = -cross x y := by
  funext i; fin_cases i <;> simp [cross] <;> ring

theorem plane_stretch (G : Good f) (n0 : n ≠ 0) (h : OnPlane n f) :
    |stretching f| ≤ 3 * gradSq f * √(lapSq f) := by
  have pr : proj (mk n n0) f = f := by
    funext k b
    show (if onP (mk n n0) k then f k b else 0) = f k b
    split_ifs with q
    · rfl
    · rw [h k (fun e => q ((onP_mk n0).2 e))]; rfl
  have bd := plane_bound G (mk n n0)
  rw [pr] at bd
  have sym : ∀ k : Mode, (onP (mk n n0) (-k) ∧ cross (eS (mk n n0)) (-k) ≠ 0)
      ↔ (onP (mk n n0) k ∧ cross (eS (mk n n0)) k ≠ 0) := by
    intro k
    rw [onP_neg, cross_neg_right, neg_ne_zero]
  have sym' : ∀ k : Mode, ¬ (onP (mk n n0) (-k) ∧ cross (eS (mk n n0)) (-k) ≠ 0)
      ↔ ¬ (onP (mk n n0) k ∧ cross (eS (mk n n0)) k ≠ 0) := fun k => not_congr (sym k)
  have split := grad_res G (fun k => onP (mk n n0) k ∧ cross (eS (mk n n0)) k ≠ 0) sym
  have rest_nn := grad_nn (res (fun k => ¬ (onP (mk n n0) k ∧ cross (eS (mk n n0)) k ≠ 0)) f)
  refine bd.trans ?_
  have e1 : (1:ℝ) ≤ √(nsq (eS (mk n n0)) : ℝ) := by
    have p0 : 0 < nsq (eS (mk n n0)) := nsq_pos (eS_spec (mk n n0)).2.1
    have p1 : (1:ℝ) ≤ (nsq (eS (mk n n0)) : ℝ) := by exact_mod_cast (show (1:ℤ) ≤ nsq (eS (mk n n0)) by omega)
    exact Real.le_sqrt_of_sq_le (by simpa using p1)
  have g1 : gradSq (res (fun k => onP (mk n n0) k ∧ cross (eS (mk n n0)) k ≠ 0) f) ≤ gradSq f := by
    linarith
  have g0 := grad_nn (res (fun k => onP (mk n n0) k ∧ cross (eS (mk n n0)) k ≠ 0) f)
  refine (div_le_self (mul_nonneg (mul_nonneg (by norm_num) g0) (Real.sqrt_nonneg _)) e1).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left g1 (by norm_num)) (Real.sqrt_nonneg _)

lemma gronwall_on {G g d : ℝ → ℝ} {t0 t1 : ℝ} (h : t0 ≤ t1) (cG : ContinuousOn G (Icc t0 t1))
    (cg : ContinuousOn g (Icc t0 t1)) (dG : ∀ x ∈ Ioo t0 t1, HasDerivAt G (d x) x)
    (le : ∀ x ∈ Ioo t0 t1, d x ≤ g x * G x) :
    G t1 ≤ G t0 * Real.exp (∫ r in t0..t1, g r) := by
  have ii : ∀ x ∈ Icc t0 t1, IntervalIntegrable g volume t0 x := fun x hx =>
    (cg.mono (Icc_subset_Icc le_rfl hx.2)).intervalIntegrable_of_Icc hx.1
  have cP : ContinuousOn (fun x => ∫ r in t0..x, g r) (Icc t0 t1) := by
    have := intervalIntegral.continuousOn_primitive_interval' (ii t1 (right_mem_Icc.2 h)) (left_mem_uIcc)
    rwa [uIcc_of_le h] at this
  have dP : ∀ x ∈ Ioo t0 t1, HasDerivAt (fun y => ∫ r in t0..y, g r) (g x) x := by
    intro x hx
    exact intervalIntegral.integral_hasDerivAt_right (ii x (Ioo_subset_Icc_self hx))
      ((cg.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (cg.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have anti : AntitoneOn (fun x => G x * Real.exp (-(∫ r in t0..x, g r))) (Icc t0 t1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t0 t1)
      (f' := fun x => d x * Real.exp (-(∫ r in t0..x, g r))
        + G x * (Real.exp (-(∫ r in t0..x, g r)) * (-(g x))))
      (cG.mul (Real.continuous_exp.comp_continuousOn cP.neg)) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx
      exact ((dG x hx).mul (dP x hx).neg.exp).hasDerivWithinAt
    · rw [interior_Icc] at hx
      have k : d x * Real.exp (-(∫ r in t0..x, g r))
          + G x * (Real.exp (-(∫ r in t0..x, g r)) * (-(g x)))
          = (d x - g x * G x) * Real.exp (-(∫ r in t0..x, g r)) := by ring
      rw [k]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (le x hx)) (Real.exp_pos _).le
  have q := anti (left_mem_Icc.2 h) (right_mem_Icc.2 h) h
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at q
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at q
  exact q

lemma grad_integral (D : Data u₀) (hu : MildSolution 2 1 T u₀ u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    total (u t) = total u₀ - 2 * ∫ r in (0:ℝ)..t, gradSq (u r) := by
  have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have cE : ContinuousOn (fun r => total (u r)) (Icc 0 t) := fun r hr =>
    ((dE D hu (sub hr)).continuousWithinAt).mono sub
  have cG := (Jacobs.Geometry.Discrim.grad_cont one_pos hu D).mono sub
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 cE
    (fun x hx => (dE D hu (sub (Ioo_subset_Icc_self hx))).hasDerivAt
      (Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 ht.2)))
    ((continuousOn_const.mul cG).neg.intervalIntegrable_of_Icc ht.1)
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul] at k
  have e : total (u 0) = total u₀ := by rw [hu.initial]
  linarith

def Gm (a : Field) : ℝ := gradSq a * Real.exp (9 / 4 * total a)

def Hm (a : Field) : ℝ := gradSq a + 9 / 2 * total a * Gm a

def kappa (a : Field) : ℝ := Hm a / (2 * π ^ 2) + 27 * Gm a * total a / (16 * π ^ 2)

theorem plane_bounds (D : Data u₀) (n0 : n ≠ 0) (h : OnPlane n u₀) (hu : MildSolution 2 1 T u₀ u)
    (hT : 0 ≤ T) :
    (∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ Gm u₀) ∧ ∫ r in (0:ℝ)..T, lapSq (u r) ≤ Hm u₀
      ∧ ∫ r in (0:ℝ)..T, gradSq (u r) ^ 2 ≤ Gm u₀ * total u₀ / 2 := by
  have cG : ContinuousOn (fun r => gradSq (u r)) (Icc 0 T) := Jacobs.Geometry.Discrim.grad_cont one_pos hu D
  have cL : ContinuousOn (fun r => lapSq (u r)) (Icc 0 T) := Jacobs.Geometry.Moments.mom_cont one_pos hu D 2
  have G0 : gradSq (u 0) = gradSq u₀ := by rw [hu.initial]
  have half : ∀ t ∈ Icc (0:ℝ) T, ∫ r in (0:ℝ)..t, gradSq (u r) ≤ total u₀ / 2 := by
    intro t ht
    have k := grad_integral D hu ht
    have := total_nn (u t)
    linarith
  have str : ∀ r ∈ Icc (0:ℝ) T, |stretching (u r)| ≤ 3 * gradSq (u r) * √(lapSq (u r)) := fun r hr =>
    plane_stretch (good_along D hu hr) n0 (sol_plane (by norm_num : (3:ℝ) / 2 < 2) one_pos hu h r hr)
  have dGat : ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt (fun r => gradSq (u r))
      (2 * stretching (u x) - 2 * lapSq (u x)) x := fun x hx =>
    (dG D hu (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have young : ∀ r ∈ Icc (0:ℝ) T, 2 * stretching (u r) - 2 * lapSq (u r) ≤ 9 / 2 * gradSq (u r) * gradSq (u r)
      ∧ 2 * stretching (u r) - 2 * lapSq (u r) ≤ 9 * gradSq (u r) ^ 2 - lapSq (u r) := by
    intro r hr
    have S := (le_abs_self _).trans (str r hr)
    have L0 : 0 ≤ lapSq (u r) := Jacobs.Geometry.Near.lapSq_nonneg' _
    have sq : √(lapSq (u r)) ^ 2 = lapSq (u r) := Real.sq_sqrt L0
    constructor
    · nlinarith [sq_nonneg (√(lapSq (u r)) - 3 / 2 * gradSq (u r))]
    · nlinarith [sq_nonneg (√(lapSq (u r)) - 3 * gradSq (u r))]
  have bound : ∀ t ∈ Icc (0:ℝ) T, gradSq (u t) ≤ Gm u₀ := by
    intro t ht
    have sub : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
    have k := gronwall_on (G := fun r => gradSq (u r)) (g := fun r => 9 / 2 * gradSq (u r)) ht.1 (cG.mono sub)
      (continuousOn_const.mul (cG.mono sub))
      (fun x hx => dGat x ⟨hx.1, lt_of_lt_of_le hx.2 ht.2⟩)
      (fun x hx => (young x (sub (Ioo_subset_Icc_self hx))).1)
    rw [intervalIntegral.integral_const_mul] at k
    simp only [G0] at k
    refine k.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (grad_nn u₀))
    have := half t ht
    linarith
  have Gm0 : 0 ≤ Gm u₀ := mul_nonneg (grad_nn _) (Real.exp_pos _).le
  have iG : IntervalIntegrable (fun r => gradSq (u r)) volume 0 T := cG.intervalIntegrable_of_Icc hT
  have iL : IntervalIntegrable (fun r => lapSq (u r)) volume 0 T := cL.intervalIntegrable_of_Icc hT
  have iQ : IntervalIntegrable (fun r => gradSq (u r) ^ 2) volume 0 T := (cG.pow 2).intervalIntegrable_of_Icc hT
  have sqI : ∫ r in (0:ℝ)..T, gradSq (u r) ^ 2 ≤ Gm u₀ * total u₀ / 2 := by
    have m := intervalIntegral.integral_mono_on hT iQ (iG.const_mul (Gm u₀)) (fun r hr => by
      rw [_root_.sq]; exact mul_le_mul_of_nonneg_right (bound r hr) (grad_nn _))
    rw [intervalIntegral.integral_const_mul] at m
    have := mul_le_mul_of_nonneg_left (half T ⟨hT, le_rfl⟩) Gm0
    linarith
  refine ⟨bound, ?_, sqI⟩
  have dS : IntervalIntegrable (fun r => 2 * stretching (u r) - 2 * lapSq (u r)) volume 0 T :=
    ((continuousOn_const.mul (Jacobs.Geometry.Dissipation.stretching_continuous one_pos hu D hT)).sub
      (continuousOn_const.mul cL)).intervalIntegrable_of_Icc hT
  have k := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT cG dGat dS
  have m := intervalIntegral.integral_mono_on hT dS ((iQ.const_mul 9).sub iL) (fun r hr => (young r hr).2)
  rw [intervalIntegral.integral_sub (iQ.const_mul 9) iL, intervalIntegral.integral_const_mul, k] at m
  have gT := grad_nn (u T)
  simp only [G0] at m
  unfold Hm
  nlinarith [sqI, gT, m]

lemma plane_top (D : Data u₀) (n0 : n ≠ 0) (h : OnPlane n u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) :
    Tstar = ⊤ := by
  by_contra htop
  refine Jacobs.Geometry.Continuation.grad_unbounded one_pos D.smooth D.div D.real hmax htop
    (Gm u₀) fun t t0 tT => ?_
  have hu := Jacobs.Geometry.Slab.mild_before hmax htop t0 tT
  exact (plane_bounds D n0 h hu t0).1 t ⟨t0, le_rfl⟩

theorem plane_global (D : Data u₀) (n0 : n ≠ 0) (h : OnPlane n u₀) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u)
      ∧ ∀ t : ℝ, 0 ≤ t → OnPlane n (u t) ∧ gradSq (u t) ≤ Gm u₀
        ∧ ∫ r in (0:ℝ)..t, lapSq (u r) ≤ Hm u₀ := by
  obtain ⟨Tstar, u, hmax⟩ := OpenObligations.Torus.Maximal.K5_maximal_exists 2 1 (by norm_num) one_pos
    u₀ (D.smooth 2) D.div
  have top := plane_top D n0 h hmax
  have all : ∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u := fun T hT =>
    hmax.mild T hT (by rw [top]; exact ENNReal.ofReal_lt_top)
  refine ⟨u, all, fun t t0 => ?_⟩
  have hu := all t t0
  have b := plane_bounds D n0 h hu t0
  exact ⟨sol_plane (by norm_num : (3:ℝ) / 2 < 2) one_pos hu h t ⟨t0, le_rfl⟩, b.1 t ⟨t0, le_rfl⟩, b.2.1⟩

lemma data_along (D : Data u₀) (hu : MildSolution 2 1 T u₀ u) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : Data (u t) :=
  ⟨fun r => Jacobs.Geometry.Moments.inHs_along one_pos hu D r ht, (good_along D hu ht).d,
    (good_along D hu ht).r, (good_along D hu ht).z⟩

lemma bounded_after (D : Data u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) {t : ℝ}
    (ht : t ∈ Ico (0:ℝ) Tstar.toReal) (B : ℝ)
    (later : ∀ s ∈ Ico t Tstar.toReal, gradSq (u s) ≤ B) : False := by
  have hu := Jacobs.Geometry.Slab.mild_before hmax htop ht.1 ht.2
  have cG : ContinuousOn (fun r => gradSq (u r)) (Icc 0 t) := Jacobs.Geometry.Discrim.grad_cont one_pos hu D
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn cG).bddAbove
  refine Jacobs.Geometry.Continuation.grad_unbounded one_pos D.smooth D.div D.real hmax htop
    (max C B) fun s s0 sT => ?_
  rcases le_or_gt s t with q | q
  · exact (hC ⟨s, ⟨s0, q⟩, rfl⟩).trans (le_max_left _ _)
  · exact (later s ⟨q.le, sT⟩).trans (le_max_right _ _)

lemma restart (D : Data u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) {t s : ℝ}
    (t0 : 0 ≤ t) (ts : t ≤ s) (sT : s < Tstar.toReal) :
    MildSolution 2 1 (s - t) (u t) (fun r => u (t + r)) ∧ Data (u t) := by
  have hu := Jacobs.Geometry.Slab.mild_before hmax htop (t0.trans ts) sT
  exact ⟨OpenObligations.Torus.Restart.mild_restart 2 1 s (by norm_num) u₀ u hu t ⟨t0, ts⟩,
    data_along D hu ⟨t0, ts⟩⟩

theorem never_planar (D : Data u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) (n0 : n ≠ 0)
    {t : ℝ} (ht : t ∈ Ico (0:ℝ) Tstar.toReal) : ¬ OnPlane n (u t) := by
  intro h
  refine bounded_after D hmax htop ht (Gm (u t)) fun s hs => ?_
  obtain ⟨v, Dt⟩ := restart D hmax htop ht.1 hs.1 hs.2
  have k := (plane_bounds Dt n0 h v (sub_nonneg.2 hs.1)).1 (s - t) ⟨sub_nonneg.2 hs.1, le_rfl⟩
  simpa using k

theorem fluct_never_zero (D : Data u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    (j : Fin 3) {t : ℝ} (ht : t ∈ Ico (0:ℝ) Tstar.toReal) : fl j (u t) ≠ 0 := by
  intro z
  have n0 : (Pi.single j 1 : Mode) ≠ 0 := by
    intro q
    have := congrFun q j
    simp at this
  refine never_planar D hmax htop n0 ht fun k hk => ?_
  have e : dot (Pi.single j 1) k = k j := by
    rw [dot3]; fin_cases j <;> simp
  rw [e] at hk
  funext b
  have := congrFun (congrFun z k) b
  simpa [fl, hk] using this

theorem plane_neighbourhood (Da : Data a) (n0 : n ≠ 0) (pa : OnPlane n a) (D : Data u₀)
    (small : gradSq (u₀ - a) * Real.exp (kappa a) < π ^ 2) :
    ∃ u : ℝ → Field, (∀ T : ℝ, 0 ≤ T → MildSolution 2 1 T u₀ u)
      ∧ ∀ t : ℝ, 0 ≤ t → gradSq (u t) ≤ 2 * Gm a + 2 * π ^ 2 := by
  obtain ⟨U, Usol, Ub⟩ := plane_global Da n0 pa
  have π0 := Real.pi_pos
  have hκ : ∀ s : ℝ, 0 ≤ s → ∫ r in (0:ℝ)..s, Jacobs.Geometry.Near.cf 1 (U r) ≤ kappa a := by
    intro s s0
    have hU := Usol s s0
    have b := plane_bounds Da n0 pa hU s0
    have cG : ContinuousOn (fun r => gradSq (U r)) (Icc 0 s) := Jacobs.Geometry.Discrim.grad_cont one_pos hU Da
    have cL : ContinuousOn (fun r => lapSq (U r)) (Icc 0 s) := Jacobs.Geometry.Moments.mom_cont one_pos hU Da 2
    have iL := cL.intervalIntegrable_of_Icc (μ := volume) s0
    have iQ := (cG.pow 2).intervalIntegrable_of_Icc (μ := volume) s0
    have e : ∫ r in (0:ℝ)..s, Jacobs.Geometry.Near.cf 1 (U r)
        = (∫ r in (0:ℝ)..s, lapSq (U r)) / (2 * π ^ 2)
          + 27 / (8 * π ^ 2) * ∫ r in (0:ℝ)..s, gradSq (U r) ^ 2 := by
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add]
      · refine intervalIntegral.integral_congr fun r _ => ?_
        unfold Jacobs.Geometry.Near.cf; ring
      · exact iL.div_const _
      · exact iQ.const_mul _
    rw [e]
    unfold kappa
    refine add_le_add (div_le_div_of_nonneg_right b.2.1 (by positivity)) ?_
    refine (mul_le_mul_of_nonneg_left b.2.2 (by positivity)).trans (le_of_eq ?_)
    ring
  have small' : gradSq (u₀ - a) * Real.exp (kappa a) < π ^ 2 * (1:ℝ) ^ 2 := by simpa using small
  have r := Jacobs.Geometry.Near.near_global_int (ν := 1) one_pos D Da Usol hκ (fun s s0 => (Ub s s0).2.1) small'
  simpa using r

theorem never_certified (D : Data u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤)
    (Da : Data a) (n0 : n ≠ 0) (pa : OnPlane n a) {t : ℝ} (ht : t ∈ Ico (0:ℝ) Tstar.toReal) :
    π ^ 2 ≤ gradSq (u t - a) * Real.exp (kappa a) := by
  by_contra c
  push Not at c
  have Dt := data_along D (Jacobs.Geometry.Slab.mild_before hmax htop ht.1 ht.2) ⟨ht.1, le_rfl⟩
  obtain ⟨w, wsol, wb⟩ := plane_neighbourhood Da n0 pa Dt c
  refine bounded_after D hmax htop ht (2 * Gm a + 2 * π ^ 2) fun s hs => ?_
  obtain ⟨v, _⟩ := restart D hmax htop ht.1 hs.1 hs.2
  have d0 : 0 ≤ s - t := sub_nonneg.2 hs.1
  have q := OpenObligations.Torus.Restart.K5_uniqueness 2 1 (s - t) (by norm_num) one_pos (u t) _ w v
    (wsol _ d0) (s - t) ⟨d0, le_rfl⟩
  have k := wb (s - t) d0
  have e : u (t + (s - t)) = w (s - t) := q
  rw [show t + (s - t) = s by ring] at e
  rw [e]; exact k

lemma data_zero : Data (0 : Field) := by
  refine ⟨fun r b => ?_, fun k => ?_, fun k b => ?_, rfl⟩
  · unfold InHsS
    exact summable_zero.congr fun k => by simp
  · simp
  · simp

lemma onPlane_zero : OnPlane n (0 : Field) := fun _ _ => rfl

lemma Gm_zero : Gm (0 : Field) = 0 := by
  unfold Gm; rw [Jacobs.Geometry.Near.grad_zero, zero_mul]

lemma total_zero : total (0 : Field) = 0 := by
  unfold total modeE; simp

lemma kappa_zero : kappa (0 : Field) = 0 := by
  unfold kappa Hm; rw [Gm_zero, total_zero, Jacobs.Geometry.Near.grad_zero]; simp

lemma grad_zero_of_total (h : InHs 2 f) (z : total f = 0) : gradSq f = 0 := by
  have sm : Summable fun k => modeE f k := summable_modeE h
  have m : ∀ k, modeE f k = 0 := fun k => by
    have a1 : modeE f k ≤ total f := sm.le_tsum k (fun j _ => modeE_nn f j)
    exact le_antisymm (z ▸ a1) (modeE_nn f k)
  unfold gradSq
  simp [m]

lemma small_is_global (D : Data u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) {t : ℝ} (t0 : 0 ≤ t)
    (tT : ENNReal.ofReal t < Tstar) (small : gradSq (u t) < π ^ 2) : Tstar = ⊤ := by
  by_contra htop
  have ht : t ∈ Ico (0:ℝ) Tstar.toReal := ⟨t0, (ENNReal.ofReal_lt_iff_lt_toReal t0 htop).1 tT⟩
  have n0 : (Pi.single 0 1 : Mode) ≠ 0 := by
    intro q
    have := congrFun q 0
    simp at this
  have c := never_certified D hmax htop data_zero n0 onPlane_zero ht
  rw [kappa_zero, Real.exp_zero, mul_one, sub_zero] at c
  exact absurd small (not_lt.2 c)

lemma small_by_deadline (D : Data u₀) (hu : MildSolution 2 1 (total u₀ / (2 * π ^ 2)) u₀ u) :
    ∃ t ∈ Icc (0:ℝ) (total u₀ / (2 * π ^ 2)), gradSq (u t) < π ^ 2 := by
  by_contra c
  push Not at c
  have π0 := Real.pi_pos
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = total u₀ / (2 * π ^ 2) := ⟨_, rfl⟩
  rw [← hτ] at hu c
  have τ0 : 0 ≤ τ := by rw [hτ]; exact div_nonneg (total_nn _) (by positivity)
  have mt : τ ∈ Icc (0:ℝ) τ := ⟨τ0, le_rfl⟩
  have k := grad_integral D hu mt
  have cG : ContinuousOn (fun r => gradSq (u r)) (Icc 0 τ) := Jacobs.Geometry.Discrim.grad_cont one_pos hu D
  have m := intervalIntegral.integral_mono_on τ0 (_root_.intervalIntegrable_const (μ := volume) (c := π ^ 2))
    (cG.intervalIntegrable_of_Icc τ0) (fun r hr => c r hr)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at m
  have eτ : τ * π ^ 2 = total u₀ / 2 := by rw [hτ]; field_simp
  have z : total (u τ) = 0 := le_antisymm (by linarith) (total_nn _)
  have g := grad_zero_of_total (hu.inHs τ mt) z
  have := c τ mt
  rw [g] at this
  have : 0 < π ^ 2 := by positivity
  linarith

theorem global_iff_small_by_deadline (D : Data u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) :
    Tstar = ⊤ ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ total u₀ / (2 * π ^ 2) ∧ ENNReal.ofReal t < Tstar
      ∧ gradSq (u t) < π ^ 2 := by
  constructor
  · intro top
    have τ0 : 0 ≤ total u₀ / (2 * π ^ 2) := div_nonneg (total_nn _) (by positivity)
    have hu := hmax.mild _ τ0 (by rw [top]; exact ENNReal.ofReal_lt_top)
    obtain ⟨t, ht, sm⟩ := small_by_deadline D hu
    exact ⟨t, ht.1, ht.2, by rw [top]; exact ENNReal.ofReal_lt_top, sm⟩
  · rintro ⟨t, t0, _, tT, sm⟩
    exact small_is_global D hmax t0 tT sm

theorem lifespan_deadline (D : Data u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u) (htop : Tstar ≠ ⊤) :
    Tstar.toReal ≤ total u₀ / (2 * π ^ 2)
      ∧ ∀ t ∈ Ico (0:ℝ) Tstar.toReal, π ^ 2 ≤ gradSq (u t) := by
  have big : ∀ t ∈ Ico (0:ℝ) Tstar.toReal, π ^ 2 ≤ gradSq (u t) := by
    intro t ht
    by_contra c
    push Not at c
    exact htop (small_is_global D hmax ht.1 ((ENNReal.ofReal_lt_iff_lt_toReal ht.1 htop).2 ht.2) c)
  refine ⟨?_, big⟩
  by_contra c
  push Not at c
  have τ0 : 0 ≤ total u₀ / (2 * π ^ 2) := div_nonneg (total_nn _) (by positivity)
  have hu := Jacobs.Geometry.Slab.mild_before hmax htop τ0 c
  obtain ⟨t, ht, sm⟩ := small_by_deadline D hu
  exact absurd sm (not_lt.2 (big t ⟨ht.1, lt_of_le_of_lt ht.2 c⟩))

end Jacobs.Geometry.Selection
