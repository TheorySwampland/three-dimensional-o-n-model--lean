module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Unit
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! Testing the residual against each local event makes its local
conditional expectation zero. This extends the factorization on one
side without an exponential moment assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open MeasureTheory Filter QFTInfra.Foundation
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Separation.Independent (test_iff)

variable {μ : FieldLaw 2} {V W B : Set (Point 2)} {X Y : Field 2 → ℝ}

theorem test_zero (hy : MemLp Y 2 μ.toMeasure)
    (h : ∀ Z : Field 2 → ℝ, Measurable[info V] Z → (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) →
      (∫ ω, Y ω * Z ω ∂μ.toMeasure) = 0)
    (hX : Measurable[info V] X) (hx : MemLp X 2 μ.toMeasure) :
    (∫ ω, Y ω * X ω ∂μ.toMeasure) = 0 := by
  have hh : (fun _ => (0:ℝ)) =ᵐ[μ.toMeasure] μ.toMeasure[Y | info V] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (info_le V) (hy.integrable one_le_two)
      (fun _ _ _ => (integrable_const (0:ℝ)).integrableOn) ?_ stronglyMeasurable_const.aestronglyMeasurable
    intro s hs _
    let Z := s.indicator (fun _ => (1:ℝ))
    have hz : Measurable[info V] Z := measurable_const.indicator hs
    have hi := h Z hz fun ω => by by_cases hw : ω ∈ s <;> simp [Z,hw]
    rw [integral_zero,← integral_indicator (info_le V s hs),← hi]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    by_cases hw : ω ∈ s <;> simp [Z,hw]
  rw [Recovery.Relay.Label.integral_mul_condExp (info_le V) (hy.integrable one_le_two) hX
    (hy.integrable_mul hx)]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hh] with ω hω
  rw [← hω,zero_mul]

theorem extend (hy : MemLp Y 2 μ.toMeasure)
    (h : ∀ Z : Field 2 → ℝ, Measurable[info V] Z → (∀ ω, 0 ≤ Z ω ∧ Z ω ≤ 1) →
      μ.toMeasure[Z * Y | info B] =ᵐ[μ.toMeasure]
        μ.toMeasure[Z | info B] * μ.toMeasure[Y | info B])
    (hX : Measurable[info V] X) (hx : MemLp X 2 μ.toMeasure) :
    μ.toMeasure[X * Y | info B] =ᵐ[μ.toMeasure]
      μ.toMeasure[X | info B] * μ.toMeasure[Y | info B] := by
  refine (test_iff hx hy).mpr fun s hs => test_zero
    ((hy.sub (hy.condExp one_le_two)).indicator (info_le B s hs).nullMeasurableSet)
      (fun Z hz hu => ?_) hX hx
  have hv : UnitTest Z := ⟨hz.mono (info_le V) le_rfl,hu⟩
  exact (test_iff (hv.two _) hy).mp (h Z hz hu) s hs

theorem swap
    (h : μ.toMeasure[X * Y | info B] =ᵐ[μ.toMeasure]
      μ.toMeasure[X | info B] * μ.toMeasure[Y | info B]) :
    μ.toMeasure[Y * X | info B] =ᵐ[μ.toMeasure]
      μ.toMeasure[Y | info B] * μ.toMeasure[X | info B] := by
  rw [mul_comm Y X, mul_comm (μ.toMeasure[Y | info B])]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
