module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer.Square
import Mathlib.Probability.CondVar

/-! Identifying a common record modulo null sets. A variable that
is readable on both sides of a conditional split has zero conditional
variance. The converse uses continuity of predictions as the faces
move back to their original positions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Filter MeasureTheory ProbabilityTheory Transfer
open scoped Topology

variable {Ω : Type*} {U J : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {ρ : Measure Ω} {X : Ω → ℝ} {D : ℕ → MeasurableSpace Ω}

/-- Strong convergence of the regional prediction operators. -/
def ProjectionLimit (ρ : Measure Ω) (D : ℕ → MeasurableSpace Ω) (U : MeasurableSpace Ω) : Prop :=
  ∀ X : Ω → ℝ, MemLp X 2 ρ →
    Tendsto (fun n => ∫ ω, ((ρ[X | D n]) ω - (ρ[X | U]) ω)^2 ∂ρ) atTop (𝓝 0)

variable [IsProbabilityMeasure ρ]

theorem ProjectionLimit.reading (h : ProjectionLimit ρ D U) (hu : U ≤ m)
    (hx : AEStronglyMeasurable[U] X ρ) (hX : MemLp X 2 ρ) :
    Square ρ (fun n => ρ[X | D n]) X := by
  refine ⟨hX,fun _ => hX.condExp one_le_two,(h X hX).congr fun n => integral_congr_ae ?_⟩
  filter_upwards [condExp_of_aestronglyMeasurable' hu hx (hX.integrable one_le_two)] with ω hω
  rw [hω]

omit [IsProbabilityMeasure ρ] in
private theorem readable (hX : MemLp X 2 ρ)
    (h : (∫ ω, (X ω - (ρ[X | J]) ω)^2 ∂ρ) = 0) :
    AEStronglyMeasurable[J] X ρ := by
  have hi : Integrable (fun ω => (X ω - (ρ[X | J]) ω)^2) ρ :=
    (hX.sub (hX.condExp one_le_two)).integrable_sq
  refine ⟨ρ[X | J],stronglyMeasurable_condExp,?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h] with ω hω
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hω)

/-- Any observation available on every approximating side is also
available on the limiting side, up to a null set. -/
theorem ProjectionLimit.recover (h : ProjectionLimit ρ D U) (hd : ∀ n, D n ≤ m)
    (hj : ∀ n, J ≤ D n) (hx : AEStronglyMeasurable[J] X ρ) (hX : MemLp X 2 ρ) :
    AEStronglyMeasurable[U] X ρ := by
  refine readable hX (tendsto_nhds_unique tendsto_const_nhds
    ((h X hX).congr fun n => integral_congr_ae ?_))
  filter_upwards [condExp_of_aestronglyMeasurable' (hd n) (hx.mono (hj n))
    (hX.integrable one_le_two)] with ω hω
  rw [hω]

theorem common (hj : J ≤ m) (hX : MemLp X 2 ρ)
    (h : ρ[X * X | J] =ᵐ[ρ] ρ[X | J] * ρ[X | J]) :
    AEStronglyMeasurable[J] X ρ := by
  have hv : Var[X; ρ | J] =ᵐ[ρ] 0 := by
    refine (condVar_ae_eq_condExp_sq_sub_sq_condExp hj hX).trans ?_
    rw [sq,sq]
    exact h.mono fun ω hω => sub_eq_zero.mpr hω
  apply readable hX
  have he := integral_congr_ae hv
  rw [condVar,integral_condExp hj] at he
  simp only [Pi.zero_apply,integral_zero] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
