module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Independent.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Independent.Orthogonal
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-! A conditional split on all real exponentials extends first on
one side and then on the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent

open MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (Window info info_le record measurable_record evaluate)

variable {μ : FieldLaw 2} {U V W : Set (Point 2)} {X Y : Field 2 → ℝ}

private theorem swap
    (h : μ.toMeasure[X * Y | info W] =ᵐ[μ.toMeasure]
      μ.toMeasure[X | info W] * μ.toMeasure[Y | info W]) :
    μ.toMeasure[Y * X | info W] =ᵐ[μ.toMeasure]
      μ.toMeasure[Y | info W] * μ.toMeasure[X | info W] := by
  rw [mul_comm Y X, mul_comm (μ.toMeasure[Y | info W])]
  exact h

private theorem left
    (hm : ∀ f : SpinTest 2, HasCompactSupport ⇑f →
      MemLp (fun ω : Field 2 => Real.exp (ω f)) 2 μ.toMeasure)
    (hY : Measurable Y) (hy : MemLp Y 2 μ.toMeasure)
    (h : ∀ f : Window U,
      let F := fun ω : Field 2 => Real.exp (ω f.val)
      μ.toMeasure[F * Y | info W] =ᵐ[μ.toMeasure]
        μ.toMeasure[F | info W] * μ.toMeasure[Y | info W])
    (hX : Measurable[info U] X) (hx : MemLp X 2 μ.toMeasure) :
    μ.toMeasure[X * Y | info W] =ᵐ[μ.toMeasure]
      μ.toMeasure[X | info W] * μ.toMeasure[Y | info W] := by
  refine (test_iff hx hy).mpr fun s hs => ?_
  have hi := info_le W s hs
  have hc : Measurable (μ.toMeasure[Y | info W]) :=
    stronglyMeasurable_condExp.measurable.mono (info_le W) le_rfl
  exact orthogonal hm ((hY.sub hc).indicator hi)
    ((hy.sub (hy.condExp one_le_two)).indicator hi.nullMeasurableSet)
    (fun f => (test_iff (hm f.val f.property.1) hy).mp (h f) s hs) hX hx

/-- The local real exponentials determine conditional independence for
all square integrable readings of the two magnetic regions. -/
theorem conditional
    (hm : ∀ f : SpinTest 2, HasCompactSupport ⇑f →
      MemLp (fun ω : Field 2 => Real.exp (ω f)) 2 μ.toMeasure)
    (h : Split μ U V W) : Conditional μ U V W := by
  intro X Y hX hY hx hy
  refine left hm (hY.mono (info_le V) le_rfl) hy ?_ hX hx
  intro f
  exact swap (left hm (continuous_eval_const f.val).rexp.measurable
    (hm f.val f.property.1) (fun g => swap (h f g)) hY hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent
end
