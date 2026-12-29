module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Independent.Record
import Mathlib.MeasureTheory.Function.FactorsThrough
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Density

/-! A square integrable variable orthogonal to all supported
exponentials is orthogonal to every square integrable local reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent

open MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (Window info info_le record measurable_record evaluate)

variable {μ : FieldLaw 2} {U V W : Set (Point 2)} {X Y : Field 2 → ℝ}
open Stress.Shear.Net.Law

/-- Tilt the field law by the positive and negative parts of the test.
Agreement on all exponentials identifies the magnetic marginals of
these finite measures without a choice of conditional laws. -/
theorem orthogonal
    (hm : ∀ f : SpinTest 2, HasCompactSupport ⇑f →
      MemLp (fun ω : Field 2 => Real.exp (ω f)) 2 μ.toMeasure)
    (hY : Measurable Y) (hy : MemLp Y 2 μ.toMeasure)
    (h : ∀ f : Window U, (∫ ω, Y ω * Real.exp (ω f.val) ∂μ.toMeasure) = 0)
    (hX : Measurable[info U] X) (hx : MemLp X 2 μ.toMeasure) :
    (∫ ω, Y ω * X ω ∂μ.toMeasure) = 0 := by
  let A := tilt μ.toMeasure (fun ω => max (Y ω) 0)
  let B := tilt μ.toMeasure (fun ω => max (-Y ω) 0)
  have hp : Measurable (fun ω => max (Y ω) 0) := hY.max measurable_const
  have hn : Measurable (fun ω => max (-Y ω) 0) := hY.neg.max measurable_const
  have : IsFiniteMeasure A := tilt_finite hp (fun _ => le_max_right ..) hy.pos_part
  have : IsFiniteMeasure B := tilt_finite hn (fun _ => le_max_right ..) hy.neg_part
  have hl (f : Window U) := hm f.val f.property.1
  have he : A.map (record U) = B.map (record U) :=
    record_eq (fun f => tilt_integrable hp (fun _ => le_max_right ..) hy.pos_part (hl f))
      (fun f => sub_eq_zero.mp ((tilt_diff hY hy (hl f)).trans (h f)))
  obtain ⟨g,hg,hf⟩ := hX.exists_eq_measurable_comp
  have hk := congrArg (fun M => ∫ y, g y ∂M) he
  change (∫ y, g y ∂A.map (record U)) = ∫ y, g y ∂B.map (record U) at hk
  rw [integral_map (measurable_record U).aemeasurable hg.aestronglyMeasurable,
    integral_map (measurable_record U).aemeasurable hg.aestronglyMeasurable] at hk
  have hz : (∫ ω, X ω ∂A) = ∫ ω, X ω ∂B := by rw [hf]; exact hk
  exact (tilt_diff hY hy hx).symm.trans (sub_eq_zero.mpr hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Independent
end
