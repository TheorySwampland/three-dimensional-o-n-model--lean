module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Build

/-! Read the analytic inverse of the bordered system at an arbitrary vector of measured values. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border

open Network Network.Flow
open scoped Classical Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    {m : ℕ} [NeZero m] {A B b C : ℝ} {hb : 0 < b} {o : Sheet A B b} {V : Flow.Family → ℝ}

theorem read_inverse (S : Symbol C hb o (κ × κ)) (U : Symbol C hb o (κ × Fin m))
    (hS : S.weight = Weight.one) (hU : U.weight = Weight.one) (hV : Steady C hb o V)
    (N : Fin m → κ → ℝ) (h : IsUnit (border N (bounded (Sum.elim (S.form V) (U.form V)))))
    (W : Flow.Family → ℝ) (i j : κ ⊕ Fin m) :
    (Symbol.bordered S U hS hU hV N h).form W (i,j) =
      entry i j ((arrange (S.form W) (U.form W) N)⁻¹ʳ) := by
  unfold Symbol.bordered
  erw [Symbol.through_form,Symbol.elim_form]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Border
end
