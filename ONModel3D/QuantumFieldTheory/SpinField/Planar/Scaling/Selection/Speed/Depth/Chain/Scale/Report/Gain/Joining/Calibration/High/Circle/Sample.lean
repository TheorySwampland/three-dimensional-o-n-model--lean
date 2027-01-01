module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Extract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Lift

/-! Scalar traces on finite vectors. Products are only taken for
analytic factors at the chosen base. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open scoped Classical

variable {ι κ J : Type} [Fintype ι] [Fintype κ] [CommRing J] [Algebra ℝ J]
    (t : Mark.Trace ι J)

def sampled (x : (ι → ℝ) → κ → ℝ) : κ → J := fun i => t.take fun z => x z i

theorem take_add {x y : (ι → ℝ) → ℝ} (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0) :
    t.take (fun z => x z + y z) = t.take x + t.take y := by
  let f (i : Bool) := if i then x else y
  have hf : ∀ i, AnalyticAt ℝ (f i) 0 := by
    intro i
    cases i
    · exact hy
    · exact hx
  simpa [Fintype.sum_bool,f] using t.sum hf

theorem sampled_form {L : (ι → ℝ) → (κ → ℝ) →L[ℝ] ℝ} {x : (ι → ℝ) → κ → ℝ}
    (hL : AnalyticAt ℝ L 0) (hx : AnalyticAt ℝ x 0) :
    t.take (fun z => L z (x z)) = t.form L (sampled t x) := by
  have he (z) : L z (x z) = ∑ j : κ, L z (Pi.single j 1) * x z j := by
    have hr : x z = ∑ j : κ, x z j • (Pi.single j (1:ℝ) : κ → ℝ) := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hr,map_sum]
    exact Finset.sum_congr rfl (fun j _ => by rw [map_smul,smul_eq_mul,mul_comm])
  have h (j) : AnalyticAt ℝ (fun z => L z (Pi.single j 1)) 0 :=
    analytic_apply hL analyticAt_const
  simp only [he]
  rw [t.sum (f := fun j z => L z (Pi.single j 1) * x z j)
    (fun j => (h j).mul (Grid.index_analytic hx j))]
  change _ = ∑ j : κ, t.take (fun z => L z (Pi.single j 1)) * t.take (fun z => x z j)
  exact Finset.sum_congr rfl fun j _ => t.mul (h j) (Grid.index_analytic hx j)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
