module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
public import ONModel3D.StatisticalMechanics.Stiffness.Definition
public import Mathlib.Analysis.Calculus.MeanValue

/-! One-parameter groups of a compact space, observables that are differentiable
along the orbits, and means weighted by the change of an energy. The slope of a
weighted mean is again a weighted mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open MeasureTheory

variable {Ω : Type*} [TopologicalSpace Ω]


/-- A jointly continuous one-parameter group. -/
structure Turn (Ω : Type*) [TopologicalSpace Ω] where
  move : ℝ → Ω → Ω
  continuous_move : Continuous (Function.uncurry move)
  move_zero : ∀ σ, move 0 σ = σ
  move_add : ∀ s t σ, move (s + t) σ = move t (move s σ)

namespace Turn

variable {T : Turn Ω} {F F' G G' E X Y : Ω → ℝ}

theorem continuous_right (T : Turn Ω) (t : ℝ) : Continuous (T.move t) :=
  T.continuous_move.comp (continuous_const.prodMk continuous_id)

theorem move_neg (T : Turn Ω) (t : ℝ) (σ : Ω) : T.move (-t) (T.move t σ) = σ := by
  rw [← T.move_add, add_neg_cancel, T.move_zero]

/-- `G` is the derivative of the continuous observable `F` along the orbits. -/
structure HasSlope (T : Turn Ω) (F G : Ω → ℝ) : Prop where
  base : Continuous F
  slope : Continuous G
  deriv : ∀ t σ, HasDerivAt (fun r => F (T.move r σ)) (G (T.move t σ)) t

theorem hasSlope_const (T : Turn Ω) (c : ℝ) : T.HasSlope (fun _ => c) fun _ => 0 :=
  ⟨continuous_const, continuous_const, fun t _ => hasDerivAt_const t c⟩

theorem HasSlope.add (h : T.HasSlope F F') (h' : T.HasSlope G G') :
    T.HasSlope (fun σ => F σ + G σ) fun σ => F' σ + G' σ :=
  ⟨h.base.add h'.base, h.slope.add h'.slope, fun t σ => (h.deriv t σ).add (h'.deriv t σ)⟩

theorem HasSlope.const_mul (h : T.HasSlope F F') (c : ℝ) :
    T.HasSlope (fun σ => c * F σ) fun σ => c * F' σ :=
  ⟨continuous_const.mul h.base, continuous_const.mul h.slope, fun t σ => (h.deriv t σ).const_mul c⟩

theorem HasSlope.mul (h : T.HasSlope F F') (h' : T.HasSlope G G') :
    T.HasSlope (fun σ => F σ * G σ) fun σ => F' σ * G σ + F σ * G' σ :=
  ⟨h.base.mul h'.base, (h.slope.mul h'.base).add (h.base.mul h'.slope),
    fun t σ => (h.deriv t σ).mul (h'.deriv t σ)⟩

/-- A bounded slope bounds the change along the orbit. -/
theorem HasSlope.abs_sub_le (h : T.HasSlope F G) {C : ℝ} {σ : Ω} {t : ℝ}
    (hC : ∀ s, |s| ≤ |t| → |G (T.move s σ)| ≤ C) : |F (T.move t σ) - F σ| ≤ C * |t| := by
  have h1 := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le (C := C)
    (f := fun r => F (T.move r σ)) (x := 0) (y := t) (fun s _ => (h.deriv s σ).hasDerivWithinAt)
    (fun s hs => hC s (abs_le.mpr hs)) ⟨by simp, by simp⟩ (abs_le.mp le_rfl)
  simpa [T.move_zero] using h1

section Mean

variable [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The mean after a turn, with the exponential of the energy change as density. -/
def tilt (T : Turn Ω) (E : Ω → ℝ) (μ : Measure Ω) (F : Ω → ℝ) (t : ℝ) : ℝ :=
  ∫ σ, F (T.move t σ) * Real.exp (E (T.move t σ) - E σ) ∂μ

omit [CompactSpace Ω] [OpensMeasurableSpace Ω] [IsFiniteMeasure μ] in
theorem tilt_zero : T.tilt E μ F 0 = ∫ σ, F σ ∂μ := by
  simp only [tilt, T.move_zero, sub_self, Real.exp_zero, mul_one]

omit [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] in
theorem continuous_weight (hF : Continuous F) (hE : Continuous E) :
    Continuous fun p : ℝ × Ω => F (T.move p.1 p.2) * Real.exp (E (T.move p.1 p.2) - E p.2) :=
  (hF.comp T.continuous_move).mul ((hE.comp T.continuous_move).sub (hE.comp continuous_snd)).rexp

theorem integrable_continuous (hF : Continuous F) : Integrable F μ :=
  hF.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integrable_tilt (hF : Continuous F) (hE : Continuous E) (t : ℝ) :
    Integrable (fun σ => F (T.move t σ) * Real.exp (E (T.move t σ) - E σ)) μ :=
  integrable_continuous ((T.continuous_weight hF hE).comp (continuous_const.prodMk continuous_id))

/-- The slope of a weighted mean contains the slope of the energy. -/
theorem hasDerivAt_tilt (hF : T.HasSlope F G) (hE : T.HasSlope E X) (t : ℝ) :
    HasDerivAt (T.tilt E μ F) (T.tilt E μ (fun σ => G σ + F σ * X σ) t) t := by
  refine PhaseDiagram.Infrared.hasDerivAt_integral_compact
    (fun t σ => F (T.move t σ) * Real.exp (E (T.move t σ) - E σ))
    (fun t σ => (G (T.move t σ) + F (T.move t σ) * X (T.move t σ)) *
      Real.exp (E (T.move t σ) - E σ))
    (fun t => (T.continuous_weight hF.base hE.base).comp (continuous_const.prodMk continuous_id))
    (T.continuous_weight (hF.slope.add (hF.base.mul hE.slope)) hE.base) (fun t σ => ?_) t
  refine ((hF.deriv t σ).mul ((hE.deriv t σ).sub_const (E σ)).exp).congr_deriv ?_
  ring

theorem continuous_tilt (hF : T.HasSlope F G) (hE : T.HasSlope E X) :
    Continuous (T.tilt E μ F) :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_tilt hF hE t).continuousAt

theorem tilt_pos [NeZero μ] (hE : Continuous E) (t : ℝ) : 0 < T.tilt E μ (fun _ => 1) t := by
  simp only [tilt, one_mul]
  exact integral_exp_pos (integrable_continuous
    (((hE.comp (T.continuous_right t)).sub hE).rexp))

end Mean

end Turn

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
