import E37P60_Cost_v1

set_option linter.all false
set_option maxHeartbeats 1600000

open MeasureTheory Set Filter Topology
open OpenObligations.Torus OpenObligations.Torus.Energy
open Jacobs.Geometry.Transfer Jacobs.Geometry.Interaction Jacobs.Geometry.Dissipation Jacobs.Geometry.Agmon Jacobs.Geometry.Fluct Jacobs.Geometry.Periodic
open Jacobs.Geometry.Supply (good_along dE)
open Jacobs.Geometry.Slab
open scoped BigOperators Real

noncomputable section

namespace Jacobs.Geometry.Planes

open _root_.Classical

variable {u₀ f : Field} {u : ℝ → Field} {Tstar : ENNReal} {T : ℝ}

def short (N : ℕ) (c : Plane) : Prop := ∀ i, |eS c i| ≤ (N:ℤ)

def near (N : ℕ) (f : Field) : ℝ := ∑' c : Plane, if short N c then stretching (proj c f) else 0

def far (N : ℕ) (f : Field) : ℝ := stretching f - near N f

def inNear (N : ℕ) (p : Mode × Mode) : Prop := ∃ c, cls p = some c ∧ short N c

lemma near_fibres (G : Good f) (N : ℕ) :
    HasSum (fun c : Plane => if short N c then stretching (proj c f) else 0)
      (∑' p, if inNear N p then term f p else 0) := by
  obtain ⟨g, hg⟩ : ∃ g : Mode × Mode → ℝ, g = fun p => if inNear N p then term f p else 0 := ⟨_, rfl⟩
  have sg : Summable g := by
    refine Summable.of_norm_bounded (summ_term G).norm fun p => ?_
    rw [hg]; dsimp only; split_ifs
    exacts [le_rfl, by simp]
  have h := sg.hasSum.tsum_fiberwise cls
  have z : ∀ x ∉ Set.range (some : Plane → Option Plane), (∑' p : cls ⁻¹' {x}, g p) = 0 := by
    intro x hx
    cases x with
    | some c => exact absurd ⟨c, rfl⟩ hx
    | none =>
      have : ∀ p : cls ⁻¹' {(none : Option Plane)}, g p = 0 := by
        rintro ⟨p, hp⟩
        have hp' : cls p = none := hp
        rw [hg]; dsimp only
        refine if_neg fun ⟨c, hc, _⟩ => ?_
        rw [hp'] at hc; exact absurd hc (by simp)
      simp [this]
  have h' := ((Option.some_injective Plane).hasSum_iff z).2 h
  have e : (∑' p, g p) = ∑' p, if inNear N p then term f p else 0 := by rw [hg]
  rw [e] at h'
  refine h'.congr_fun fun c => ?_
  show (if short N c then stretching (proj c f) else 0) = ∑' p : cls ⁻¹' {some c}, g p
  rw [tsum_subtype (cls ⁻¹' {some c}) g]
  have pt : ∀ p, (cls ⁻¹' {some c}).indicator g p = if short N c then term (proj c f) p else 0 := by
    intro p
    rw [Set.indicator_apply, term_proj]
    by_cases q : cls p = some c
    · have m : p ∈ cls ⁻¹' {some c} := q
      rw [if_pos m, hg]; dsimp only
      have e2 : inNear N p ↔ short N c := by
        constructor
        · rintro ⟨d, hd, sd⟩
          rw [q, Option.some_inj] at hd
          rwa [hd]
        · exact fun s => ⟨c, q, s⟩
      by_cases s : short N c
      · rw [if_pos (e2.2 s), if_pos s, if_pos q]
      · rw [if_neg (fun t => s (e2.1 t)), if_neg s]
    · have m : p ∉ cls ⁻¹' {some c} := q
      rw [if_neg m]
      split_ifs <;> rfl
  rw [tsum_congr pt]
  by_cases s : short N c
  · simp only [if_pos s]
    exact (stretch_hasSum (good_proj G c)).tsum_eq.symm
  · simp only [if_neg s, tsum_zero]

lemma near_eq (G : Good f) (N : ℕ) : near N f = ∑' p, if inNear N p then term f p else 0 :=
  (near_fibres G N).tsum_eq

lemma far_hasSum (G : Good f) (N : ℕ) :
    HasSum (fun c : Plane => if short N c then 0 else stretching (proj c f)) (far N f) := by
  have a := plane_decomposition G
  have b := (near_fibres G N).summable.hasSum
  have h := a.sub b
  unfold far near
  refine h.congr_fun fun c => ?_
  split_ifs <;> simp

lemma near_le (G : Good f) (N : ℕ) : |near N f| ≤ 78 * (N:ℝ) ^ 2 * gradSq f * √(lapSq f) := by
  have s : Summable fun c : Plane => if short N c then stretching (proj c f) else 0 :=
    (near_fibres G N).summable
  unfold near
  rw [← Real.norm_eq_abs]
  have s' : Summable fun c : Plane => ‖if short N c then stretching (proj c f) else 0‖ := s.norm
  refine (norm_tsum_le_tsum_norm s').trans (Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) fun V => ?_)
  have e : ∑ c ∈ V, ‖if short N c then stretching (proj c f) else 0‖
      = ∑ c ∈ V.filter (short N), |stretching (proj c f)| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [e]
  exact short_union G N _ fun c hc => (Finset.mem_filter.1 hc).2

lemma cont_term (hu : MildSolution 2 1 T u₀ u) (p : Mode × Mode) :
    ContinuousOn (fun s => term (u s) p) (Icc 0 T) := by
  have hc : ∀ k a, ContinuousOn (fun s => u s k a) (Icc 0 T) := fun k a =>
    Jacobs.Geometry.Dissipation.coeff_cont hu k a
  have hv : ∀ k a, ContinuousOn (fun s => vort (u s) k a) (Icc 0 T) := by
    intro k a
    fin_cases a <;> simp only [vort, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    · exact continuousOn_const.mul ((continuousOn_const.mul (hc k 2)).sub (continuousOn_const.mul (hc k 1)))
    · exact continuousOn_const.mul ((continuousOn_const.mul (hc k 0)).sub (continuousOn_const.mul (hc k 2)))
    · exact continuousOn_const.mul ((continuousOn_const.mul (hc k 1)).sub (continuousOn_const.mul (hc k 0)))
  have t : ContinuousOn (fun s => tri3 (vort (u s)) (u s) (vort (u s)) p) (Icc 0 T) := by
    unfold tri3
    refine continuousOn_finsetSum _ fun a _ => ((hv p.1 a).star).mul ?_
    exact (continuousOn_finsetSum _ fun i _ => (hv p.2 i).mul continuousOn_const).mul (hc _ a)
  unfold term
  exact Complex.continuous_re.comp_continuousOn (continuousOn_const.mul (continuousOn_const.mul t))

lemma aem_tsum {ι : Type} [Countable ι] (F : ι → ℝ → ℝ) (T : ℝ)
    (hF : ∀ i, AEMeasurable (F i) (volume.restrict (Icc 0 T)))
    (s : ∀ x ∈ Icc (0:ℝ) T, Summable fun i => F i x) :
    AEMeasurable (fun x => ∑' i, F i x) (volume.restrict (Icc 0 T)) := by
  refine aemeasurable_of_tendsto_metrizable_ae (f := fun V : Finset ι => fun x => ∑ i ∈ V, F i x)
    atTop (fun V => ?_) ?_
  · exact V.aemeasurable_fun_sum fun i _ => hF i
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
    exact (s x hx).hasSum

lemma aem_cut {T : ℝ} (N : ℝ → ℕ) (hN : AEMeasurable N (volume.restrict (Icc 0 T))) (Q : ℕ → Prop) [∀ n, Decidable (Q n)]
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 T)) :
    AEMeasurable (fun s => if Q (N s) then g s else 0) (volume.restrict (Icc 0 T)) := by
  have a : AEMeasurable (fun s => (fun n : ℕ => if Q n then (1:ℝ) else 0) (N s))
      (volume.restrict (Icc 0 T)) :=
    (measurable_from_nat (f := fun n : ℕ => if Q n then (1:ℝ) else 0)).comp_aemeasurable hN
  refine (a.mul (hg.aemeasurable measurableSet_Icc)).congr (Eventually.of_forall fun s => ?_)
  show (if Q (N s) then (1:ℝ) else 0) * g s = if Q (N s) then g s else 0
  split_ifs <;> simp

lemma aem_near (D : Data u₀) (hu : MildSolution 2 1 T u₀ u) (N : ℝ → ℕ)
    (hN : AEMeasurable N (volume.restrict (Icc 0 T))) :
    AEMeasurable (fun s => near (N s) (u s)) (volume.restrict (Icc 0 T)) := by
  have a : AEMeasurable (fun s => ∑' p, if inNear (N s) p then term (u s) p else 0)
      (volume.restrict (Icc 0 T)) := by
    refine aem_tsum (fun p s => if inNear (N s) p then term (u s) p else 0) T
      (fun p => aem_cut N hN (fun n => inNear n p) _ (cont_term hu p)) (fun x hx => ?_)
    refine Summable.of_norm_bounded (summ_term (good_along D hu hx)).norm fun p => ?_
    split_ifs
    exacts [le_rfl, by simp]
  refine a.congr ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_))
  exact (near_eq (good_along D hu hx) (N x)).symm

lemma int_dom {T : ℝ} (hT : 0 ≤ T) (g b : ℝ → ℝ) (hg : AEMeasurable g (volume.restrict (Icc 0 T)))
    (hb : ContinuousOn b (Icc 0 T)) (le : ∀ s ∈ Icc (0:ℝ) T, |g s| ≤ b s) :
    IntervalIntegrable g volume 0 T := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  refine Integrable.mono' (hb.integrableOn_Icc) hg.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs]; exact le x hx

lemma remaining (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) : ∃ R : ℝ → ℝ, (∀ s ∈ Ico (0:ℝ) Tstar.toReal, 0 < R s)
      ∧ (∀ s ∈ Ico (0:ℝ) Tstar.toReal, R s ≤ R 0) ∧ R 0 ≤ total u₀ / 2
      ∧ (∀ b ∈ Ico (0:ℝ) Tstar.toReal, ContinuousOn R (Icc 0 b))
      ∧ (∀ b ∈ Ico (0:ℝ) Tstar.toReal, ∀ x ∈ Ioo (0:ℝ) b, HasDerivAt R (-(gradSq (u x))) x)
      ∧ (∀ ε > 0, ∃ t₁ ∈ Ico (0:ℝ) Tstar.toReal, ∀ t ∈ Ico t₁ Tstar.toReal, R t < ε) := by
  have Tm0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun s => total (u s) := ⟨_, rfl⟩
  have zT : (0:ℝ) ∈ Ico (0:ℝ) Tstar.toReal := ⟨le_rfl, Tm0⟩
  have E0 : E 0 = total u₀ := by
    rw [hE]; show total (u 0) = _
    rw [(mild_before hmax htop le_rfl Tm0).initial]
  have dEat : ∀ b, 0 ≤ b → b < Tstar.toReal → ∀ x ∈ Ioo (0:ℝ) b,
      HasDerivAt E (-(2 * gradSq (u x))) x := by
    intro b b0 bT x hx
    have hu := mild_before hmax htop b0 bT
    rw [hE]
    exact (dE D hu (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have cE : ∀ b, 0 ≤ b → b < Tstar.toReal → ContinuousOn E (Icc 0 b) := by
    intro b b0 bT x hx
    have hu := mild_before hmax htop b0 bT
    rw [hE]
    exact (dE D hu hx).continuousWithinAt
  have anti : StrictAntiOn E (Ico 0 Tstar.toReal) := by
    intro a ha b hb ab
    have hu := mild_before hmax htop hb.1 hb.2
    have s : StrictAntiOn E (Icc 0 b) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 b) (cE b hb.1 hb.2) fun x hx => ?_
      rw [interior_Icc] at hx
      rw [(dEat b hb.1 hb.2 x hx).deriv]
      have G0 := grad_pos_along one_pos hu D h0 (Ioo_subset_Icc_self hx)
      linarith
    exact s ⟨ha.1, ab.le⟩ ⟨hb.1, le_rfl⟩ ab
  obtain ⟨m, hm⟩ : ∃ m, m = sInf (E '' Ico (0:ℝ) Tstar.toReal) := ⟨_, rfl⟩
  have ne : (E '' Ico (0:ℝ) Tstar.toReal).Nonempty := ⟨E 0, 0, zT, rfl⟩
  have En : ∀ s, 0 ≤ E s := fun s => by rw [hE]; exact total_nn _
  have bdd : BddBelow (E '' Ico (0:ℝ) Tstar.toReal) := ⟨0, by
    rintro y ⟨s, _, rfl⟩; exact En s⟩
  have m0 : 0 ≤ m := by
    rw [hm]; exact le_csInf ne (by rintro y ⟨s, _, rfl⟩; exact En s)
  have mle : ∀ s ∈ Ico (0:ℝ) Tstar.toReal, m ≤ E s := fun s hs => by
    rw [hm]; exact csInf_le bdd ⟨s, hs, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun s => (E s - m) / 2 := ⟨_, rfl⟩
  refine ⟨R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have s' : (s + Tstar.toReal) / 2 ∈ Ico (0:ℝ) Tstar.toReal :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have lt := anti hs s' (by linarith [hs.2])
    have := mle _ s'
    rw [hR]; show 0 < (E s - m) / 2
    linarith
  · intro s hs
    have := anti.antitoneOn zT hs hs.1
    rw [hR]; show (E s - m) / 2 ≤ (E 0 - m) / 2
    linarith
  · rw [hR]; show (E 0 - m) / 2 ≤ total u₀ / 2
    rw [E0]; linarith
  · intro b hb
    rw [hR]; exact ((cE b hb.1 hb.2).sub continuousOn_const).div_const 2
  · intro b hb x hx
    rw [hR]
    exact (((dEat b hb.1 hb.2 x hx).sub_const m).div_const 2).congr_deriv (by ring)
  · intro ε ε0
    have lt : sInf (E '' Ico (0:ℝ) Tstar.toReal) < m + 2 * ε := by rw [← hm]; linarith
    obtain ⟨y, ⟨t₁, ht₁, rfl⟩, hy⟩ := exists_lt_of_csInf_lt ne lt
    refine ⟨t₁, ht₁, fun t ht => ?_⟩
    have tI : t ∈ Ico (0:ℝ) Tstar.toReal := ⟨ht₁.1.trans ht.1, ht.2⟩
    have a := anti.antitoneOn ht₁ tI ht.1
    rw [hR]; show (E t - m) / 2 < ε
    linarith

lemma pay (R g : ℝ → ℝ) {T γ R0 : ℝ} (hT : 0 ≤ T) (γ1 : γ < 1) (R00 : 0 ≤ R0)
    (pos : ∀ s ∈ Icc (0:ℝ) T, 0 < R s) (cR : ContinuousOn R (Icc 0 T))
    (dR : ∀ x ∈ Ioo (0:ℝ) T, HasDerivAt R (-(g x)) x) (cg : ContinuousOn g (Icc 0 T))
    (start : R 0 = R0) :
    ContinuousOn (fun s => (R0 / R s) ^ γ * g s) (Icc 0 T)
      ∧ ∫ s in (0:ℝ)..T, (R0 / R s) ^ γ * g s ≤ R0 / (1 - γ) := by
  have ne : ∀ s ∈ Icc (0:ℝ) T, R s ≠ 0 := fun s hs => (pos s hs).ne'
  have c1 : ContinuousOn (fun s => (R0 / R s) ^ γ) (Icc 0 T) := by
    refine ContinuousOn.rpow_const (continuousOn_const.div cR ne) fun s hs => ?_
    rcases eq_or_lt_of_le R00 with z | z
    · have h0T : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT⟩
      have := pos 0 h0T
      rw [start, ← z] at this
      exact absurd this (lt_irrefl _)
    · exact Or.inl (div_pos z (pos s hs)).ne'
  have c : ContinuousOn (fun s => (R0 / R s) ^ γ * g s) (Icc 0 T) := c1.mul cg
  refine ⟨c, ?_⟩
  have R0p : 0 < R0 := start ▸ pos 0 ⟨le_rfl, hT⟩
  have γ' : 0 < 1 - γ := by linarith
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun s => -(R0 ^ γ / (1 - γ)) * R s ^ (1 - γ) := ⟨_, rfl⟩
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F)
    (f' := fun s => (R0 / R s) ^ γ * g s) hT
    (by
      rw [hF]
      exact continuousOn_const.mul (cR.rpow_const fun s _ => Or.inr γ'.le))
    (fun x hx => by
      have Rx := pos x (Ioo_subset_Icc_self hx)
      have d := ((dR x hx).rpow_const (p := 1 - γ) (Or.inl Rx.ne')).const_mul (-(R0 ^ γ / (1 - γ)))
      rw [hF]
      refine d.congr_deriv ?_
      have e : R x ^ (1 - γ - 1) = (R x ^ γ)⁻¹ := by
        rw [show 1 - γ - 1 = -γ by ring, Real.rpow_neg Rx.le]
      rw [e, Real.div_rpow R0p.le Rx.le]
      have := γ'.ne'
      have := (Real.rpow_pos_of_pos Rx γ).ne'
      field_simp)
    (c.intervalIntegrable_of_Icc hT)
  rw [ftc, hF]
  dsimp only
  rw [start]
  have a : 0 ≤ R T ^ (1 - γ) := Real.rpow_nonneg (pos T ⟨hT, le_rfl⟩).le _
  have b : R0 ^ γ * R0 ^ (1 - γ) = R0 := by
    rw [← Real.rpow_add R0p, show γ + (1 - γ) = 1 by ring, Real.rpow_one]
  have q : 0 ≤ R0 ^ γ / (1 - γ) := div_nonneg (Real.rpow_nonneg R0p.le _) γ'.le
  have e : R0 ^ γ / (1 - γ) * R0 ^ (1 - γ) = R0 / (1 - γ) := by rw [div_mul_eq_mul_div, b]
  have := mul_nonneg q a
  nlinarith

lemma log_grad_tendsto (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) :
    Tendsto (fun t => Real.log (gradSq (u t))) (𝓝[<] Tstar.toReal) atTop := by
  have Tm0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  refine tendsto_atTop.2 fun X => ?_
  obtain ⟨e, he⟩ : ∃ e, e = Real.exp X := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; exact Real.exp_pos _
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 64 * π ^ 2 / 3 / (2 * e ^ 2) := ⟨_, rfl⟩
  have c0 : (0:ℝ) < 64 * π ^ 2 / 3 := by positivity
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have lo : max 0 (Tstar.toReal - δ) < Tstar.toReal := max_lt Tm0 (by linarith)
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT lo) fun t ht => ?_
  have t0 : 0 ≤ t := (le_max_left _ _).trans ht.1.le
  have tT : t < Tstar.toReal := ht.2
  have rate := lifespan_rate D h0 hmax htop t0 tT
  have gap : Tstar.toReal - t ≤ δ := by
    have := (le_max_right (0:ℝ) (Tstar.toReal - δ)).trans ht.1.le
    linarith
  have G0 : 0 < gradSq (u t) :=
    grad_pos_along one_pos (mild_before hmax htop t0 tT) D h0 ⟨t0, le_rfl⟩
  have big : e ≤ gradSq (u t) := by
    by_contra bad
    have bad' := (not_le.1 bad).le
    have s : gradSq (u t) ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ G0.le bad' 2
    have m : gradSq (u t) ^ 2 * (Tstar.toReal - t) ≤ e ^ 2 * δ :=
      mul_le_mul s gap (by linarith) (sq_nonneg _)
    have v : e ^ 2 * δ = 64 * π ^ 2 / 3 / 2 := by
      rw [hδ]; field_simp
    linarith
  show X ≤ Real.log (gradSq (u t))
  have := Real.log_le_log e0 big
  rwa [he, Real.log_exp] at this

theorem far_excess (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) (γ : ℝ) (γ0 : 0 < γ) (γ1 : γ < 1) :
    ∃ N : ℝ → ℕ, MonotoneOn N (Ico 0 Tstar.toReal)
      ∧ (∀ M : ℕ, ∃ t₁ ∈ Ico (0:ℝ) Tstar.toReal, ∀ t ∈ Ico t₁ Tstar.toReal, M ≤ N t)
      ∧ (∀ t ∈ Ico (0:ℝ) Tstar.toReal,
          IntervalIntegrable (fun s => (2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s)) volume 0 t
          ∧ Real.log (gradSq (u t)) - Real.log (gradSq u₀) - 3042 * total u₀ / (1 - γ)
            ≤ ∫ s in (0:ℝ)..t, (2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s))
      ∧ Tendsto (fun t => ∫ s in (0:ℝ)..t, (2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s))
          (𝓝[<] Tstar.toReal) atTop := by
  have Tm0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have zT : (0:ℝ) ∈ Ico (0:ℝ) Tstar.toReal := ⟨le_rfl, Tm0⟩
  obtain ⟨R, Rpos, Rle, R0le, cR, dR, Rsmall⟩ := remaining D h0 hmax htop
  have R00 := Rpos 0 zT
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℕ, N = fun s => ⌊(R 0 / R s) ^ (γ / 4)⌋₊ := ⟨_, rfl⟩
  have γ4 : 0 < γ / 4 := by positivity
  have Ranti : ∀ a ∈ Ico (0:ℝ) Tstar.toReal, ∀ b ∈ Ico (0:ℝ) Tstar.toReal, a ≤ b → R b ≤ R a := by
    intro a ha b hb ab
    have : AntitoneOn R (Icc 0 b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) (cR b hb) (fun x hx => ?_) (fun x hx => ?_)
      · rw [interior_Icc] at hx
        exact (dR b hb x hx).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hx
        rw [(dR b hb x hx).deriv]
        have := Jacobs.Geometry.Near.gradSq_nonneg' (u x)
        linarith
    exact this ⟨ha.1, ab⟩ ⟨hb.1, le_rfl⟩ ab
  have mono : MonotoneOn N (Ico 0 Tstar.toReal) := by
    intro a ha b hb ab
    rw [hN]
    refine Nat.floor_mono (Real.rpow_le_rpow (div_nonneg R00.le (Rpos a ha).le) ?_ γ4.le)
    exact div_le_div_of_nonneg_left R00.le (Rpos b hb) (Ranti a ha b hb ab)
  have top : ∀ M : ℕ, ∃ t₁ ∈ Ico (0:ℝ) Tstar.toReal, ∀ t ∈ Ico t₁ Tstar.toReal, M ≤ N t := by
    intro M
    obtain ⟨P, hP⟩ : ∃ P, P = (M:ℝ) ^ (γ / 4)⁻¹ := ⟨_, rfl⟩
    have P0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have P1 : 0 < P + 1 := by linarith
    obtain ⟨t₁, ht₁, small⟩ := Rsmall (R 0 / (P + 1)) (div_pos R00 P1)
    refine ⟨t₁, ht₁, fun t ht => ?_⟩
    have tI : t ∈ Ico (0:ℝ) Tstar.toReal := ⟨ht₁.1.trans ht.1, ht.2⟩
    have Rt := Rpos t tI
    have big : P ≤ R 0 / R t := by
      rw [le_div_iff₀ Rt]
      have a : P * R t ≤ (P + 1) * (R 0 / (P + 1)) :=
        mul_le_mul (by linarith) (small t ht).le Rt.le P1.le
      rwa [mul_div_cancel₀ _ P1.ne'] at a
    rw [hN]
    refine Nat.le_floor ?_
    have e : (M:ℝ) = P ^ (γ / 4) := by
      rw [hP, Real.rpow_inv_rpow (Nat.cast_nonneg _) γ4.ne']
    rw [e]
    exact Real.rpow_le_rpow P0 big γ4.le
  have main : ∀ t ∈ Ico (0:ℝ) Tstar.toReal,
      IntervalIntegrable (fun s => (2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s)) volume 0 t
      ∧ Real.log (gradSq (u t)) - Real.log (gradSq u₀) - 3042 * total u₀ / (1 - γ)
        ≤ ∫ s in (0:ℝ)..t, (2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s) := by
    intro t ht
    have hu := mild_before hmax htop ht.1 ht.2
    have sub : ∀ s ∈ Icc (0:ℝ) t, s ∈ Ico (0:ℝ) Tstar.toReal := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    have cG := gradSq_cont hu
    have cH := lapSq_cont hu
    have cS := Jacobs.Geometry.Dissipation.stretching_continuous one_pos hu D ht.1
    have G0 : ∀ s ∈ Icc (0:ℝ) t, 0 < gradSq (u s) := fun s hs => grad_pos_along one_pos hu D h0 hs
    have P := pay R (fun s => gradSq (u s)) (γ := γ) (R0 := R 0) ht.1 γ1 R00.le
      (fun s hs => Rpos s (sub s hs)) (cR t ht) (dR t ht) cG rfl
    have cP : ContinuousOn (fun s => (R 0 / R s) ^ (γ / 2)) (Icc 0 t) :=
      (continuousOn_const.div (cR t ht) fun s hs => (Rpos s (sub s hs)).ne').rpow_const
        fun s hs => Or.inl (div_pos R00 (Rpos s (sub s hs))).ne'
    have aN : AEMeasurable N (volume.restrict (Icc 0 t)) :=
      aemeasurable_restrict_of_monotoneOn measurableSet_Icc (mono.mono fun s hs => sub s hs)
    have N2 : ∀ s ∈ Icc (0:ℝ) t, (N s : ℝ) ^ 2 ≤ (R 0 / R s) ^ (γ / 2) := by
      intro s hs
      have Rs := Rpos s (sub s hs)
      have q : 0 ≤ R 0 / R s := (div_pos R00 Rs).le
      have le : (N s : ℝ) ≤ (R 0 / R s) ^ (γ / 4) := by
        rw [hN]; exact Nat.floor_le (Real.rpow_nonneg q _)
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) le 2).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul q]
      congr 1; push_cast; ring
    have nb : ∀ s ∈ Icc (0:ℝ) t, |near (N s) (u s)|
        ≤ 78 * (N s : ℝ) ^ 2 * gradSq (u s) * √(lapSq (u s)) :=
      fun s hs => near_le (good_along D hu hs) (N s)
    have aE : AEMeasurable (fun s => (2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s))
        (volume.restrict (Icc 0 t)) := by
      unfold far
      exact ((((cS.aemeasurable measurableSet_Icc).sub (aem_near D hu N aN)).const_mul 2).sub
        (cH.aemeasurable measurableSet_Icc)).div (cG.aemeasurable measurableSet_Icc)
    have intE : IntervalIntegrable (fun s => (2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s))
        volume 0 t := by
      refine int_dom ht.1 _ (fun s => (2 * |stretching (u s)|
        + 2 * (78 * (R 0 / R s) ^ (γ / 2) * gradSq (u s) * √(lapSq (u s))) + lapSq (u s)) / gradSq (u s))
        aE ?_ (fun s hs => ?_)
      · refine ContinuousOn.div ?_ cG fun s hs => (G0 s hs).ne'
        refine ((continuousOn_const.mul cS.abs).add (continuousOn_const.mul ?_)).add cH
        exact ((continuousOn_const.mul cP).mul cG).mul cH.sqrt
      · have G := G0 s hs
        have H : 0 ≤ lapSq (u s) := Jacobs.Geometry.Near.lapSq_nonneg' _
        have n := (nb s hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (N2 s hs) (by norm_num : (0:ℝ) ≤ 78)) G.le) (Real.sqrt_nonneg _))
        rw [abs_div, abs_of_pos G]
        refine div_le_div_of_nonneg_right ?_ G.le
        unfold far
        have a := abs_le.1 n
        have b := neg_abs_le (stretching (u s))
        have c := le_abs_self (stretching (u s))
        rw [abs_le]
        constructor <;> linarith [a.1, a.2]
    refine ⟨intE, ?_⟩
    have ftc := log_ftc D h0 hu ht.1
    have intB : IntervalIntegrable (fun s => 6084 * ((R 0 / R s) ^ γ * gradSq (u s))) volume 0 t :=
      (continuousOn_const.mul P.1).intervalIntegrable_of_Icc ht.1
    have le : ∫ s in (0:ℝ)..t, (2 * stretching (u s) - 2 * lapSq (u s)) / gradSq (u s)
        ≤ ∫ s in (0:ℝ)..t, ((2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s)
            + 6084 * ((R 0 / R s) ^ γ * gradSq (u s))) := by
      refine intervalIntegral.integral_mono_on ht.1 (ftc.1.intervalIntegrable_of_Icc ht.1)
        (intE.add intB) fun s hs => ?_
      have G := G0 s hs
      have H : 0 ≤ lapSq (u s) := Jacobs.Geometry.Near.lapSq_nonneg' _
      have q : 0 ≤ R 0 / R s := (div_pos R00 (Rpos s (sub s hs))).le
      have N4 : ((N s : ℝ) ^ 2) ^ 2 ≤ (R 0 / R s) ^ γ := by
        refine (pow_le_pow_left₀ (sq_nonneg _) (N2 s hs) 2).trans (le_of_eq ?_)
        rw [← Real.rpow_natCast, ← Real.rpow_mul q]
        congr 1; push_cast; ring
      have am : 2 * near (N s) (u s) ≤ lapSq (u s) + 6084 * ((R 0 / R s) ^ γ) * gradSq (u s) ^ 2 := by
        have n := (le_abs_self _).trans (nb s hs)
        have sq := Real.sq_sqrt H
        have a := sq_nonneg (√(lapSq (u s)) - 78 * (N s : ℝ) ^ 2 * gradSq (u s))
        have b := mul_le_mul_of_nonneg_right N4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 6084) (sq_nonneg (gradSq (u s))))
        nlinarith
      have e : (2 * far (N s) (u s) - lapSq (u s)) / gradSq (u s)
            + 6084 * ((R 0 / R s) ^ γ * gradSq (u s))
          = (2 * far (N s) (u s) - lapSq (u s) + 6084 * ((R 0 / R s) ^ γ) * gradSq (u s) ^ 2)
            / gradSq (u s) := by
        have := G.ne'
        field_simp
      rw [e]
      refine div_le_div_of_nonneg_right ?_ G.le
      unfold far; linarith
    rw [intervalIntegral.integral_add intE intB, intervalIntegral.integral_const_mul] at le
    rw [ftc.2] at le
    have pb := P.2
    have c : 6084 * (R 0 / (1 - γ)) ≤ 3042 * total u₀ / (1 - γ) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left pb (by norm_num : (0:ℝ) ≤ 6084)
    linarith
  refine ⟨N, mono, top, main, ?_⟩
  have low : Tendsto (fun t => Real.log (gradSq (u t))
      + (-(Real.log (gradSq u₀)) - 3042 * total u₀ / (1 - γ))) (𝓝[<] Tstar.toReal) atTop :=
    tendsto_atTop_add_const_right _ _ (log_grad_tendsto D h0 hmax htop)
  refine tendsto_atTop_mono' _ ?_ low
  refine Filter.mem_of_superset (Ioo_mem_nhdsLT Tm0) fun t ht => ?_
  have := (main t ⟨ht.1.le, ht.2⟩).2
  show Real.log (gradSq (u t)) + (-(Real.log (gradSq u₀)) - 3042 * total u₀ / (1 - γ)) ≤ _
  linarith

lemma aem_grad_res (D : Data u₀) (hu : MildSolution 2 1 T u₀ u) (N : ℝ → ℕ)
    (hN : AEMeasurable N (volume.restrict (Icc 0 T))) (Q : ℕ → Mode → Prop) [∀ n, DecidablePred (Q n)] :
    AEMeasurable (fun s => gradSq (res (Q (N s)) (u s))) (volume.restrict (Icc 0 T)) := by
  have a : AEMeasurable (fun s => ∑' k, if Q (N s) k then waveSq k * modeE (u s) k else 0)
      (volume.restrict (Icc 0 T)) := by
    refine aem_tsum (fun k s => if Q (N s) k then waveSq k * modeE (u s) k else 0) T
      (fun k => aem_cut N hN (fun n => Q n k) (fun s => waveSq k * modeE (u s) k) ?_) (fun x hx => ?_)
    · refine continuousOn_const.mul ?_
      unfold modeE
      exact continuousOn_finsetSum _ fun a _ => ((Jacobs.Geometry.Dissipation.coeff_cont hu k a).norm).pow 2
    · refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) (summable_grad (i2 (good_along D hu hx)))
      · split_ifs
        exacts [mul_nonneg (waveSq_nn' _) (modeE_nn' _ _), le_rfl]
      · split_ifs
        exacts [le_rfl, mul_nonneg (waveSq_nn' _) (modeE_nn' _ _)]
  refine a.congr (Eventually.of_forall fun s => ?_)
  show (∑' k, if Q (N s) k then waveSq k * modeE (u s) k else 0) = gradSq (res (Q (N s)) (u s))
  unfold gradSq
  refine tsum_congr fun k => ?_
  unfold modeE res
  split_ifs <;> simp

lemma aem_stretch_res (D : Data u₀) (hu : MildSolution 2 1 T u₀ u) (N : ℝ → ℕ)
    (hN : AEMeasurable N (volume.restrict (Icc 0 T))) (Q : ℕ → Mode → Prop) [∀ n, DecidablePred (Q n)]
    (sym : ∀ n k, Q n (-k) ↔ Q n k) :
    AEMeasurable (fun s => stretching (res (Q (N s)) (u s))) (volume.restrict (Icc 0 T)) := by
  have a : AEMeasurable (fun s => ∑' p : Mode × Mode,
      if Q (N s) p.1 ∧ Q (N s) p.2 ∧ Q (N s) (p.1 - p.2) then term (u s) p else 0)
      (volume.restrict (Icc 0 T)) := by
    refine aem_tsum (fun p s => if Q (N s) p.1 ∧ Q (N s) p.2 ∧ Q (N s) (p.1 - p.2)
        then term (u s) p else 0) T
      (fun p => aem_cut N hN (fun n => Q n p.1 ∧ Q n p.2 ∧ Q n (p.1 - p.2)) (fun s => term (u s) p)
        (cont_term hu p)) (fun x hx => ?_)
    refine Summable.of_norm_bounded (summ_term (good_along D hu hx)).norm fun p => ?_
    split_ifs
    exacts [le_rfl, by simp]
  refine a.congr ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx => ?_))
  have Gr : Good (res (Q (N x)) (u x)) := good_res (good_along D hu hx) _ (sym (N x))
  show _ = stretching (res (Q (N x)) (u x))
  rw [← (stretch_hasSum Gr).tsum_eq]
  exact tsum_congr fun p => (term_res (Q (N x)) (u x) p).symm

theorem modes_improper (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) (d : ℕ → Mode) (hd : ∀ m, d m ≠ 0) :
    ∃ N : ℝ → ℕ, MonotoneOn N (Ico 0 Tstar.toReal)
      ∧ (∀ M : ℕ, ∃ t₁ ∈ Ico (0:ℝ) Tstar.toReal, ∀ t ∈ Ico t₁ Tstar.toReal, M ≤ N t)
      ∧ (∀ t ∈ Ico (0:ℝ) Tstar.toReal,
          IntervalIntegrable (fun s => gradSq (rest d (N s) (N s) (u s)) ^ 2) volume 0 t)
      ∧ Tendsto (fun t => ∫ s in (0:ℝ)..t, gradSq (rest d (N s) (N s) (u s)) ^ 2)
          (𝓝[<] Tstar.toReal) atTop
      ∧ (∀ t ∈ Ico (0:ℝ) Tstar.toReal, IntervalIntegrable (fun s =>
          max 0 ((2 * stretching (rest d (N s) (N s) (u s)) - lapSq (u s)) / gradSq (u s))) volume 0 t)
      ∧ Tendsto (fun t => ∫ s in (0:ℝ)..t,
          max 0 ((2 * stretching (rest d (N s) (N s) (u s)) - lapSq (u s)) / gradSq (u s)))
          (𝓝[<] Tstar.toReal) atTop := by
  obtain ⟨N, mono, top, excess, square, _⟩ := generic_modes D h0 hmax htop d hd
  have Tm0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have sub : ∀ t ∈ Ico (0:ℝ) Tstar.toReal, Icc (0:ℝ) t ⊆ Ico 0 Tstar.toReal :=
    fun t ht s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
  have aN : ∀ t ∈ Ico (0:ℝ) Tstar.toReal, AEMeasurable N (volume.restrict (Icc 0 t)) := fun t ht =>
    aemeasurable_restrict_of_monotoneOn measurableSet_Icc (mono.mono (sub t ht))
  have I1 : ∀ t ∈ Ico (0:ℝ) Tstar.toReal,
      IntervalIntegrable (fun s => gradSq (rest d (N s) (N s) (u s)) ^ 2) volume 0 t := by
    intro t ht
    have hu := mild_before hmax htop ht.1 ht.2
    refine int_dom ht.1 _ (fun s => gradSq (u s) ^ 2)
      ((aem_grad_res D hu N (aN t ht) (fun n => surv d n n)).pow_const 2) ((gradSq_cont hu).pow 2) fun s hs => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (grad_nn _) (grad_rest_le (good_along D hu hs) d _ _) 2
  have I2 : ∀ t ∈ Ico (0:ℝ) Tstar.toReal, IntervalIntegrable (fun s =>
      max 0 ((2 * stretching (rest d (N s) (N s) (u s)) - lapSq (u s)) / gradSq (u s))) volume 0 t := by
    intro t ht
    have hu := mild_before hmax htop ht.1 ht.2
    have cG := gradSq_cont hu
    have a : AEMeasurable (fun s =>
        max 0 ((2 * stretching (rest d (N s) (N s) (u s)) - lapSq (u s)) / gradSq (u s)))
        (volume.restrict (Icc 0 t)) :=
      aemeasurable_const.max ((((aem_stretch_res D hu N (aN t ht) (fun n => surv d n n) (fun n => surv_sym d n n)).const_mul 2).sub
        ((lapSq_cont hu).aemeasurable measurableSet_Icc)).div (cG.aemeasurable measurableSet_Icc))
    refine int_dom ht.1 _ (fun s => 3 / (16 * π ^ 2) * gradSq (u s) ^ 2) a
      (continuousOn_const.mul (cG.pow 2)) fun s hs => ?_
    have Gs := good_along D hu hs
    have G0 := grad_pos_along one_pos hu D h0 hs
    obtain ⟨w, hw⟩ : ∃ w, w = rest d (N s) (N s) (u s) := ⟨_, rfl⟩
    have Gw : Good w := by rw [hw]; exact good_rest Gs d _ _
    have gw : gradSq w ≤ gradSq (u s) := by rw [hw]; exact grad_rest_le Gs d _ _
    have lw : lapSq w ≤ lapSq (u s) := by rw [hw]; exact lap_rest_le Gs d _ _
    rw [← hw, abs_of_nonneg (le_max_left _ _)]
    have c0 : (0:ℝ) ≤ 3 / (16 * π ^ 2) := by positivity
    refine max_le (mul_nonneg c0 (sq_nonneg _)) ?_
    rw [div_le_iff₀ G0]
    have w0 := grad_nn w
    have main' : 2 * stretching w - lapSq w ≤ 3 / (16 * π ^ 2) * gradSq w ^ 3 := by
      by_cases z : total w = 0
      · have zero : w = 0 := zero_of_total Gw z
        have S0 : stretching w = 0 := by
          rw [stretch_det Gw]
          have m : ∀ p, mat w p = 0 := by
            intro p
            ext i l
            show Sm w i l p = 0
            simp [zero, Sm, U, ser, dF]
          simp [m]
        rw [S0]
        have l : 0 ≤ lapSq w := Jacobs.Geometry.Near.lapSq_nonneg' w
        have := mul_nonneg c0 (pow_nonneg w0 3)
        linarith
      · have tpos : 0 < total w := lt_of_le_of_ne (total_nn _) (Ne.symm z)
        have E := excess_sharp (f := w) ⟨i3 Gw, Gw.d, Gw.r, Gw.z⟩ tpos (ν := 1/2) (by norm_num)
        have v : 3 * gradSq w ^ 3 / (256 * π ^ 2 * (1/2) ^ 3) = 3 / (16 * π ^ 2) * gradSq w ^ 3 / 2 := by
          field_simp; ring
        rw [v] at E
        linarith
    have a3 : 3 / (16 * π ^ 2) * gradSq w ^ 3 ≤ 3 / (16 * π ^ 2) * gradSq (u s) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w0 gw 3) c0
    have e : 3 / (16 * π ^ 2) * gradSq (u s) ^ 2 * gradSq (u s) = 3 / (16 * π ^ 2) * gradSq (u s) ^ 3 := by
      ring
    linarith
  have grow : ∀ g : ℝ → ℝ, (∀ s, 0 ≤ g s) →
      (∀ t ∈ Ico (0:ℝ) Tstar.toReal, IntervalIntegrable g volume 0 t) →
      (∀ M : ℝ, ∃ t ∈ Ico (0:ℝ) Tstar.toReal, M ≤ ∫ s in (0:ℝ)..t, g s) →
      Tendsto (fun t => ∫ s in (0:ℝ)..t, g s) (𝓝[<] Tstar.toReal) atTop := by
    intro g g0 gi big
    refine tendsto_atTop.2 fun M => ?_
    obtain ⟨t₁, ht₁, hM⟩ := big M
    refine Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁.2) fun t ht => ?_
    have tI : t ∈ Ico (0:ℝ) Tstar.toReal := ⟨ht₁.1.trans ht.1.le, ht.2⟩
    refine hM.trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl ht₁.1 ht.1.le
      (Eventually.of_forall g0) (gi t tI)
  refine ⟨N, mono, top, I1, grow _ (fun _ => sq_nonneg _) I1 (fun M => ?_), I2,
    grow _ (fun _ => le_max_left _ _) I2 (fun M => ?_)⟩
  · obtain ⟨t, ht, h⟩ := square M
    exact ⟨t, ht, h _ (I1 t ht) fun s _ => le_rfl⟩
  · obtain ⟨t, ht, h⟩ := excess M
    exact ⟨t, ht, h _ (I2 t ht) fun s _ => le_max_right _ _⟩

def dirs (L : ℕ) : List Mode := ((box L).filter fun e => e ≠ 0).toList

def dseq (L : ℕ) (m : ℕ) : Mode := (dirs L).getD m ![1, 0, 0]

def dnum (L : ℕ) : ℕ := (dirs L).length

lemma dseq_ne (L m : ℕ) : dseq L m ≠ 0 := by
  unfold dseq
  rw [List.getD_eq_getElem?_getD]
  cases h : (dirs L)[m]? with
  | none =>
    intro z
    have := congrFun z 0
    simp at this
  | some e =>
    have m' := List.mem_of_getElem? h
    unfold dirs at m'
    rw [Finset.mem_toList, Finset.mem_filter] at m'
    exact m'.2

lemma dnum_le (L : ℕ) (L1 : 1 ≤ L) : dnum L ≤ 27 * L ^ 3 := by
  have a : dnum L ≤ (box L).card := by
    unfold dnum dirs
    rw [Finset.length_toList]
    exact Finset.card_filter_le _ _
  rw [card_box] at a
  have b : (2 * L + 1) ^ 3 ≤ (3 * L) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have c : (3 * L) ^ 3 = 27 * L ^ 3 := by ring
  omega

lemma surv_dirs (L K : ℕ) (k : Mode) : surv (dseq L) K (dnum L) k
    ↔ ∀ ν : Mode, ν ≠ 0 → (∀ i, |ν i| ≤ (L:ℤ)) → (K:ℤ) < |dot ν k| := by
  have mem : ∀ ν : Mode, ν ∈ dirs L ↔ ν ≠ 0 ∧ ∀ i, |ν i| ≤ (L:ℤ) := by
    intro ν
    unfold dirs
    rw [Finset.mem_toList, Finset.mem_filter, mem_box]
    simp only [abs_le]
    tauto
  have get : ∀ m (h : m < dnum L), dseq L m = (dirs L)[m]'h := by
    intro m h
    unfold dseq
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    rfl
  constructor
  · intro H ν ν0 νL
    obtain ⟨m, hm, e⟩ := List.getElem_of_mem ((mem ν).2 ⟨ν0, νL⟩)
    have := H m hm
    rw [get m hm, e] at this
    exact not_le.1 this
  · intro H m hm
    have q := (mem _).1 (List.getElem_mem (l := dirs L) hm)
    rw [get m hm]
    exact not_le.2 (H _ q.1 q.2)

lemma low_removed (L K : ℕ) (L1 : 1 ≤ L) (B : ℕ) (hB : 9 * B ≤ L ^ 2) (k : Mode) (hk : ∀ i, |k i| ≤ (B:ℤ)) :
    ¬ surv (dseq L) K (dnum L) k := by
  rw [surv_dirs]
  intro H
  have zero : ∀ ν : Mode, ν ≠ 0 → (∀ i, |ν i| ≤ (L:ℤ)) → dot ν k = 0 → False := by
    intro ν ν0 νL z
    have := H ν ν0 νL
    rw [z, abs_zero] at this
    exact absurd this (not_lt.2 (by positivity))
  by_cases k0 : k = 0
  · refine zero ![1, 0, 0] (fun z => ?_) (fun i => ?_) (by rw [k0, dot3]; simp)
    · have := congrFun z 0
      simp at this
    · fin_cases i <;> simp <;> omega
  obtain ⟨ν, ν0, d, n⟩ := siegel k0 B hk
  refine zero ν ν0 (fun i => ?_) (by rw [dot3] at d ⊢; linear_combination d)
  have c := (sq_le_nsq ν i).trans n
  have c' : ν i * ν i ≤ (L:ℤ) * L := by
    have : (9:ℤ) * B ≤ (L:ℤ) * L := by
      have : 9 * B ≤ L * L := by rw [← pow_two]; exact hB
      exact_mod_cast this
    omega
  rw [← abs_mul_abs_self] at c'
  by_contra bad
  have bad' := not_le.1 bad
  have := mul_lt_mul'' bad' bad' (by positivity) (by positivity)
  omega

theorem ordered_excess (D : Data u₀) (h0 : 0 < total u₀) (hmax : IsMaximalMild 2 1 u₀ Tstar u)
    (htop : Tstar ≠ ⊤) (a b γ : ℝ) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (ab : 3 * a + b ≤ γ) (γ1 : γ < 1) :
    ∃ L K : ℝ → ℕ,
      (∀ t ∈ Ico (0:ℝ) Tstar.toReal, ∀ g : ℝ → ℝ, IntervalIntegrable g volume 0 t →
          (∀ s ∈ Icc (0:ℝ) t, (2 * stretching (rest (dseq (L s)) (K s) (dnum (L s)) (u s))
              - lapSq (u s)) / gradSq (u s) ≤ g s) →
          Real.log (gradSq (u t)) - Real.log (gradSq u₀) - 405 * total u₀ / (2 * (1 - γ))
            ≤ ∫ s in (0:ℝ)..t, g s)
      ∧ (0 < a → ∀ M : ℕ, ∃ t₁ ∈ Ico (0:ℝ) Tstar.toReal, ∀ t ∈ Ico t₁ Tstar.toReal, M ≤ L t) := by
  have Tm0 : 0 < Tstar.toReal := ENNReal.toReal_pos hmax.pos.ne' htop
  have zT : (0:ℝ) ∈ Ico (0:ℝ) Tstar.toReal := ⟨le_rfl, Tm0⟩
  obtain ⟨R, Rpos, Rle, R0le, cR, dR, Rsmall⟩ := remaining D h0 hmax htop
  have R00 := Rpos 0 zT
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℕ, L = fun s => ⌊(R 0 / R s) ^ a⌋₊ := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ → ℕ, K = fun s => ⌊(R 0 / R s) ^ b⌋₊ := ⟨_, rfl⟩
  refine ⟨L, K, fun t ht g ig le => ?_, fun ap M => ?_⟩
  · have hu := mild_before hmax htop ht.1 ht.2
    have sub : ∀ s ∈ Icc (0:ℝ) t, s ∈ Ico (0:ℝ) Tstar.toReal := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    have cG := gradSq_cont hu
    have P := pay R (fun s => gradSq (u s)) (γ := γ) (R0 := R 0) ht.1 γ1 R00.le
      (fun s hs => Rpos s (sub s hs)) (cR t ht) (dR t ht) cG rfl
    have Lg := log_le D h0 hu ht.1 g (fun s => 405 * ((R 0 / R s) ^ γ * gradSq (u s))) ig
      (continuousOn_const.mul P.1) (fun s hs => by
        have Gs := good_along D hu hs
        have G0 := grad_pos_along one_pos hu D h0 hs
        have rate := planes_log_rate Gs G0 (dseq (L s)) (dseq_ne _) (K s) (dnum (L s))
        refine rate.trans (add_le_add (le s hs) ?_)
        have Rs := Rpos s (sub s hs)
        have one : 1 ≤ R 0 / R s := (one_le_div Rs).2 (Rle s (sub s hs))
        have L1 : 1 ≤ L s := by
          rw [hL]; exact Nat.le_floor (by simpa using Real.one_le_rpow one a0)
        have K1 : 1 ≤ K s := by
          rw [hK]; exact Nat.le_floor (by simpa using Real.one_le_rpow one b0)
        have q : 0 ≤ R 0 / R s := (div_pos R00 Rs).le
        have Lr : (L s : ℝ) ≤ (R 0 / R s) ^ a := by
          rw [hL]; exact Nat.floor_le (Real.rpow_nonneg q _)
        have Kr : (K s : ℝ) ≤ (R 0 / R s) ^ b := by
          rw [hK]; exact Nat.floor_le (Real.rpow_nonneg q _)
        have nr : (dnum (L s) : ℝ) ≤ 27 * (L s : ℝ) ^ 3 := by exact_mod_cast dnum_le _ L1
        have prod : (L s : ℝ) ^ 3 * (K s : ℝ) ≤ (R 0 / R s) ^ γ := by
          have e : ((R 0 / R s) ^ a) ^ 3 * (R 0 / R s) ^ b = (R 0 / R s) ^ (3 * a + b) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul q, ← Real.rpow_add (div_pos R00 Rs)]
            congr 1; push_cast; ring
          refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) Lr 3) Kr (Nat.cast_nonneg _)
            (pow_nonneg (Real.rpow_nonneg q _) 3)).trans ?_
          rw [e]; exact Real.rpow_le_rpow_of_exponent_le one ab
        have Kr1 : (1:ℝ) ≤ (K s : ℝ) := by exact_mod_cast K1
        have coef : 5 * (dnum (L s) : ℝ) * (2 * (K s : ℝ) + 1) ≤ 405 * (R 0 / R s) ^ γ := by
          have x : 5 * (dnum (L s) : ℝ) * (2 * (K s : ℝ) + 1)
              ≤ 5 * (27 * (L s : ℝ) ^ 3) * (3 * (K s : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left nr (by norm_num)) (by linarith)
              (by positivity) (by positivity)
          have y : 5 * (27 * (L s : ℝ) ^ 3) * (3 * (K s : ℝ)) = 405 * ((L s : ℝ) ^ 3 * (K s : ℝ)) := by
            ring
          linarith
        have diff0 : 0 ≤ gradSq (u s) - gradSq (rest (dseq (L s)) (K s) (dnum (L s)) (u s)) :=
          sub_nonneg.2 (grad_rest_le Gs _ _ _)
        have diff : gradSq (u s) - gradSq (rest (dseq (L s)) (K s) (dnum (L s)) (u s)) ≤ gradSq (u s) := by
          have := grad_nn (rest (dseq (L s)) (K s) (dnum (L s)) (u s)); linarith
        refine (mul_le_mul coef diff diff0 (mul_nonneg (by norm_num) (Real.rpow_nonneg q _))).trans
          (le_of_eq (by ring)))
    rw [intervalIntegral.integral_const_mul] at Lg
    have pb := mul_le_mul_of_nonneg_left P.2 (by norm_num : (0:ℝ) ≤ 405)
    have c : 405 * (R 0 / (1 - γ)) ≤ 405 * total u₀ / (2 * (1 - γ)) := by
      have g' : 0 < 1 - γ := by linarith
      rw [show 405 * total u₀ / (2 * (1 - γ)) = 405 * ((total u₀ / 2) / (1 - γ)) by
        field_simp]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right R0le g'.le) (by norm_num)
    linarith
  · obtain ⟨P, hP⟩ : ∃ P, P = (M:ℝ) ^ a⁻¹ := ⟨_, rfl⟩
    have P0 : 0 ≤ P := by rw [hP]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    have P1 : 0 < P + 1 := by linarith
    obtain ⟨t₁, ht₁, small⟩ := Rsmall (R 0 / (P + 1)) (div_pos R00 P1)
    refine ⟨t₁, ht₁, fun t ht => ?_⟩
    have tI : t ∈ Ico (0:ℝ) Tstar.toReal := ⟨ht₁.1.trans ht.1, ht.2⟩
    have Rt := Rpos t tI
    have big : P ≤ R 0 / R t := by
      rw [le_div_iff₀ Rt]
      have c : P * R t ≤ (P + 1) * (R 0 / (P + 1)) :=
        mul_le_mul (by linarith) (small t ht).le Rt.le P1.le
      rwa [mul_div_cancel₀ _ P1.ne'] at c
    rw [hL]
    refine Nat.le_floor ?_
    have e : (M:ℝ) = P ^ a := by
      rw [hP, Real.rpow_inv_rpow (Nat.cast_nonneg _) ap.ne']
    rw [e]
    exact Real.rpow_le_rpow P0 big ap.le

end Jacobs.Geometry.Planes
