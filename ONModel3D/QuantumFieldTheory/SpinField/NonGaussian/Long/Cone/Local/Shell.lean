module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.TripodFinal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Exist
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Return

/-! The readings of one far leg near the origin in terms of the potential, and the mass of two marks on two shells of different sizes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge.Chain.Local (World Leg Mark Forked limitField double magnet Around Setting Shell Round Held move field_w field_A field_J field_n_measurable lawful
  cross_mass cross_mass_nonneg)
open Bridge.Chain.Lattice (armLabel)
open Harmonic (Limit.Joint)
open Harmonic.Spatial (point index)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α t : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {b ψ φ : Point 2 → ℝ} {x y : Point 2}


/-- The potential in the coordinates of the lattice points. -/
def core (ν : ProbabilityMeasure (SpinConfiguration 2)) (v : ℕ → ℕ) (y : Point 2) : ℝ := clean (green ν v) (WithLp.toLp 2 y)

theorem core_profile (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hy : y ≠ 0) :
    Harmonic.Pair.profile ν (𝒰:Filter ℕ) v .magnetic y = core ν v y := by
  have h := hj.same (g := (𝒰:Filter ℕ)) (h := id) (tendsto_id'.mpr h𝒰) (Harmonic.Pair.labels .magnetic) (Harmonic.Pair.distinct hy)
  have hy' : WithLp.toLp 2 y ≠ (0:Space) := fun h => hy (congrArg WithLp.ofLp h)
  rw [core,clean_eq hy']
  exact h

theorem core_even (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (y : Point 2) : core ν v (0-y) = core ν v y := by
  rw [zero_sub]
  exact (regular hj hη hη').even (WithLp.toLp 2 y)

theorem core_continuous (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) : ContinuousOn (core ν v) {y | y ≠ 0} := by
  have h := (Full.core_green hj hη hη' one_pos).continuous
  have hc : ContinuousOn (fun y : Point 2 => Full.punch (potential 1 (green ν v)) (WithLp.toLp 2 y)) {y | y ≠ 0} :=
    h.comp (PiLp.continuous_toLp 2 _).continuousOn fun y hy h' => hy (congrArg WithLp.ofLp h')
  refine hc.congr fun y hy => ?_
  have hy' : WithLp.toLp 2 y ≠ (0:Space) := fun h => hy (congrArg WithLp.ofLp h)
  change _ = Full.punch (potential 1 (green ν v)) (WithLp.toLp 2 y)
  rw [core,clean_eq hy',Full.punch_of_ne hy',potential,one_mul]

theorem core_measurable (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) : Measurable (core ν v) :=
  (regular hj hη hη').measurable.comp (PiLp.continuous_toLp 2 _).measurable

theorem core_nonneg (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (y : Point 2) : 0 ≤ core ν v y :=
  (regular hj hη hη').nonneg _

variable (W : World ν η 𝒰 v)
include W

theorem leg_magnet (hb : Leg t b) (hx : ‖x‖ < t) : (limitField ν 𝒰 v t).A b x = magnet ν 𝒰 v b x := by
  obtain ⟨M,L,hB⟩ := hb.bump
  rw [field_A hx]
  have hg : Tendsto (fun i => point (v i) (index (v i) x)) (𝒰:Filter ℕ) (𝓝 x) := Harmonic.Spatial.grid_limit W.joint.grows tendsto_const_nhds
  exact tendsto_nhds_unique ((Local.good_leg W hb).limit _ (Local.spots_one hx) (fun i _ => index (v i) x) fun _ => hg)
    (Local.site_leg W hb.continuous hB hg)

/-- One arm of a far leg is the potential times the leg at the mark. -/
theorem arm_magnet (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hT : Forked ν 𝒰 v α) (b : Point 2 → ℝ) (ht : 0 < t)
    (hy : ‖y‖ < t) (hy₀ : y ≠ 0) : (limitField ν 𝒰 v t).w b 0 y = α*(core ν v y*magnet ν 𝒰 v b y) := by
  have hη := W.pos
  have hη' := W.small
  rw [field_w (by rwa [norm_zero]) hy hy₀.symm,Local.arm_integral]
  have h : ∫ q, b q*Local.tripod ν 𝒰 v 0 q y = ∫ q, (2*α*core ν v y)*(b q*Harmonic.Pair.profile ν (𝒰:Filter ℕ) v .magnetic (q-y)) := by
    refine integral_congr_ae ?_
    filter_upwards [Local.ae_ne 0,Local.ae_ne y] with q h₁ h₂
    have h₃ : (0:Point 2)-y ≠ 0 := by rw [zero_sub]; exact neg_ne_zero.mpr hy₀
    change b q*Local.tripod ν 𝒰 v 0 q y = (2*α*core ν v y)*(b q*Harmonic.Pair.profile ν (𝒰:Filter ℕ) v .magnetic (q-y))
    rw [hT 0 q y h₁.symm hy₀.symm h₂,core_profile hj h𝒰 h₃,core_even hj hη hη']
    ring
  rw [h,integral_const_mul,magnet]
  ring

omit W in
theorem pair_magnet (hT : Forked ν 𝒰 v α) (ht : 0 < t) : (limitField ν 𝒰 v t).J b b 0 = α*magnet ν 𝒰 v b 0^2 := by
  rw [field_J (by rwa [norm_zero]),Local.forked_legs hT]
  ring

/-- The mass of a mark between two far legs is almost constant near the origin. -/
theorem mass_near (ht : 0 < t) (hb : Leg t b) (hψ : Mark t 0 ψ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, ‖y‖ ≤ ρ →
    Local.mass ψ ((limitField ν 𝒰 v t).n b b y) ≤ Local.mass ψ ((limitField ν 𝒰 v t).n b b 0)+ENNReal.ofReal ε ∧
      Local.mass ψ ((limitField ν 𝒰 v t).n b b y) ≠ ⊤ := by
  obtain ⟨r,hr,hi⟩ := hψ.inside
  obtain ⟨δ,hδ,ha⟩ := hψ.away
  have around (y : Point 2) (hy : ‖y‖ ≤ δ/2) : Around r (δ/2) y ψ := ⟨hψ.continuous,hψ.nonneg,hi,fun z hz => by
    have h₁ := ha z hz
    rw [sub_zero] at h₁
    have h₂ := norm_sub_norm_le z y
    rw [dist_eq_norm]
    linarith only [h₁,h₂,hy]⟩
  let I (y : Point 2) : ℝ := ∫ z, ψ z*Local.crossValue ν 𝒰 v b b y z
  have h₀ : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
  have hc : ContinuousAt I 0 := Local.continuousAt_seq fun X hX =>
    (cross_mass W hb hb (around 0 (by rw [norm_zero]; positivity)) hr (half_pos hδ) h₀).2 X hX
  obtain ⟨ρ,hρ,h⟩ := Metric.continuousAt_iff.mp hc (4*ε) (by positivity)
  refine ⟨min (ρ/2) (min (δ/2) (t/2)),by positivity,fun y hy => ?_⟩
  have h₁ : ‖y‖ ≤ ρ/2 := hy.trans (min_le_left _ _)
  have h₂ : ‖y‖ ≤ δ/2 := hy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₃ : ‖y‖ ≤ t/2 := hy.trans ((min_le_right _ _).trans (min_le_right _ _))
  have e₁ := (cross_mass W hb hb (around y h₂) hr (half_pos hδ) (by linarith only [h₃,ht])).1
  have e₂ := (cross_mass W hb hb (around 0 (by rw [norm_zero]; positivity)) hr (half_pos hδ) h₀).1
  rw [e₁,e₂]
  refine ⟨?_,ENNReal.ofReal_ne_top⟩
  have h₄ := h (x := y) (by rw [dist_zero_right]; linarith only [h₁,hρ])
  rw [Real.dist_eq] at h₄
  have h₅ := cross_mass_nonneg W hb hb (around 0 (by rw [norm_zero]; positivity)) hr (half_pos hδ) h₀
  rw [← ENNReal.ofReal_add (div_nonneg h₅ (by norm_num)) hε.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h₆ := (abs_lt.mp h₄).2
  change I y/4 ≤ I 0/4+ε
  linarith only [h₆]

omit W in
/-- A mark weighted with the potential. -/
theorem mark_core (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hψ : Mark t 0 ψ) : Mark t 0 fun y => ψ y*core ν v y := by
  obtain ⟨δ,hδ,ha⟩ := hψ.away
  refine ⟨continuous_iff_continuousAt.mpr fun x => ?_,fun y => mul_nonneg (hψ.nonneg y) (core_nonneg hj hη hη' y),?_,?_⟩
  · by_cases hx : x = 0
    · subst hx
      have h : (fun y => ψ y*core ν v y) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0:Point 2) hδ] with y hy
        by_contra h
        have := ha y (left_ne_zero_of_mul h)
        rw [sub_zero] at this
        exact absurd (mem_ball_zero_iff.mp hy) (not_lt.mpr this)
      exact continuousAt_const.congr h.symm
    · exact hψ.continuous.continuousAt.mul ((core_continuous hj hη hη').continuousAt (isOpen_ne.mem_nhds hx))
  · obtain ⟨r,hr,hi⟩ := hψ.inside
    exact ⟨r,hr,fun y hy => hi y (left_ne_zero_of_mul hy)⟩
  · exact ⟨δ,hδ,fun y hy => ha y (left_ne_zero_of_mul hy)⟩

omit W in
theorem mass_total (φ ψ : Point 2 → ℝ) (hψ : ∀ y, 0 ≤ ψ y) : Local.mass ψ φ = ∫⁻ y, ENNReal.ofReal (ψ y*φ y) :=
  lintegral_congr fun y => (ENNReal.ofReal_mul (hψ y)).symm

omit W in
theorem double_total {H : Point 2 → Point 2 → ℝ} {M : ℝ≥0∞} (hM : M ≠ ⊤) (h : ∀ y, ψ y ≠ 0 → Local.mass φ (H y) ≤ M) :
    double ψ φ H ≤ (∫⁻ y, ENNReal.ofReal (ψ y))*M := by
  rw [double,← lintegral_mul_const' _ _ hM]
  refine lintegral_mono fun y => ?_
  by_cases hy : ψ y = 0
  · simp [hy]
  · exact mul_le_mul_right (h y hy) _

/-- The mass of a large mark before a small one. -/
theorem outer_first (hj : Limit.Joint ν η atTop v) (ht : 0 < t) (hb : Leg t b) (hψ : Mark t 0 ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ φ, Mark t 0 φ → (∀ y, φ y ≠ 0 → ‖y‖ ≤ ρ) → double ψ (fun y => φ y*core ν v y) ((limitField ν 𝒰 v t).n b b) ≤
      Local.mass φ (core ν v)*(Local.mass ψ ((limitField ν 𝒰 v t).n b b 0)+ENNReal.ofReal ε) := by
  have hη := W.pos
  have hη' := W.small
  have hL := lawful W ht
  obtain ⟨ρ,hρ,h⟩ := mass_near W ht hb hψ hε
  refine ⟨ρ,hρ,fun φ hφ hs => ?_⟩
  have hm := mark_core hj hη hη' hφ
  rw [Local.double_swap hψ.continuous hm.continuous (field_n_measurable W hb hb),mass_total (core ν v) φ hφ.nonneg]
  refine double_total (ENNReal.add_ne_top.mpr ⟨(h 0 (by rw [norm_zero]; exact hρ.le)).2,ENNReal.ofReal_ne_top⟩) fun y hy => ?_
  have e : (fun z => (limitField ν 𝒰 v t).n b b z y) = (limitField ν 𝒰 v t).n b b y := funext fun z => hL.symm_n b b z y
  rw [e]
  exact (h y (hs y (left_ne_zero_of_mul hy))).1

/-- The mass of a small mark before a large one. -/
theorem inner_first (hj : Limit.Joint ν η atTop v) (ht : 0 < t) (hb : Leg t b) (hψ : Mark t 0 ψ) : ∃ (ρ : ℝ) (M : ℝ≥0∞), 0 < ρ ∧ M ≠ ⊤ ∧
    ∀ φ : Point 2 → ℝ, (∀ y, φ y ≠ 0 → ‖y‖ ≤ ρ) → double φ (fun y => ψ y*core ν v y) ((limitField ν 𝒰 v t).n b b) ≤
      (∫⁻ y, ENNReal.ofReal (φ y))*M := by
  have hm := mark_core hj W.pos W.small hψ
  obtain ⟨ρ,hρ,h⟩ := mass_near W ht hb hm one_pos
  have h₀ := (h 0 (by rw [norm_zero]; exact hρ.le)).2
  exact ⟨ρ,_,hρ,ENNReal.add_ne_top.mpr ⟨h₀,ENNReal.ofReal_ne_top⟩,fun φ hs => double_total (ENNReal.add_ne_top.mpr ⟨h₀,ENNReal.ofReal_ne_top⟩) fun y hy => (h y (hs y hy)).1⟩

/-- Two marks on the same shell. -/
theorem same_shell (hj : Limit.Joint ν η atTop v) (ht : 0 < t) {B : Point 2 → ℝ} {P Q δ D : ℝ} (hB : Leg t B) (hb : Leg t b)
    (hφ : Round (limitField ν 𝒰 v t) t B P Q δ φ) (hD : 0 ≤ D) (hh : ∀ q : Point 2, ‖q‖ ≤ δ → Leg t (move q b) ∧ move q b ≤ D • B) (hδ : 2*δ < t) :
    double φ (fun y => φ y*core ν v y) ((limitField ν 𝒰 v t).n b b) ≤ Local.mass φ (core ν v)*ENNReal.ofReal (D^2*Q) := by
  have hη := W.pos
  have hη' := W.small
  have hL := lawful W ht
  have hm := mark_core hj hη hη' hφ.mark
  rw [Local.double_swap hφ.mark.continuous hm.continuous (field_n_measurable W hb hb),mass_total (core ν v) φ hφ.mark.nonneg]
  refine double_total ENNReal.ofReal_ne_top fun y hy => ?_
  have hy' := left_ne_zero_of_mul hy
  have e : (fun z => (limitField ν 𝒰 v t).n b b z y) = (limitField ν 𝒰 v t).n b b y := funext fun z => hL.symm_n b b z y
  rw [e]
  have n₁ := hφ.tiny y hy'
  have n₀ : 0 ≤ δ := (norm_nonneg y).trans n₁
  have h₁ : Local.mass φ ((limitField ν 𝒰 v t).n b b y) ≤ Local.mass φ fun z => D^2*(limitField ν 𝒰 v t).n B B 0 (z-y) := by
    refine Local.mass_le fun z hz => ?_
    have n₂ := hφ.tiny z hz
    exact hL.turn_n hb hD hB (by linarith only [n₁,n₀,hδ]) (by linarith only [n₂,n₀,hδ])
      ((norm_sub_le _ _).trans_lt (by linarith only [n₁,n₂,hδ])) (hh (-y) (by rwa [norm_neg]))
  refine h₁.trans ?_
  rw [Local.mass_mul (sq_nonneg D),ENNReal.ofReal_mul (sq_nonneg D)]
  exact mul_le_mul_right (hφ.cross_at y hy') _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
