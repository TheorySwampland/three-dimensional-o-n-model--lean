module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Replacement
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Uniform relative-translation disks for all admissible stress, probe and spin readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open Critical Critical.Interaction Scaling Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C H : ℝ}
  {z : Spacing → Spacing} {D : Calibration} {a : ℕ → Spacing} {m : ℕ} {s : Fin m → Slot}

/-- The comparison and single-reading estimates yield one physical disk radius
and bound for all cuts of each admissible mixed word. -/
theorem reading_cutFamily (hν : IsFreeBoundaryState betaChi ν) (hw : WallComparison ν)
    (hD : Calibrated ν Δ B z D) (hε : 0 < ε) (hf : ∀ c, FiniteComparison ν Δ c ε C)
    (hs : ∀ c, TemplateStart ν Δ B z c ε H) (hspin : SpinPrediction z)
    (ha : Vanishing a) (hal : ∀ i, Allowed D a (s i)) :
    Chart.CutFamily a (fun k => word ν Δ B z D (a k) k s) := by
  let X (k : ℕ) (i : Fin m) := reading Δ B z D (a k) k (s i)
  have hX (k : ℕ) (i : Fin m) : IsBoundedObservable (X k i) :=
    reading_bounded Δ B z (a k) k (hal i)
  obtain ⟨r, hr, hsup⟩ := common_reading_support Δ B z ha hal
  have hb := squareBound_of_wall hν hw ha hX
    (fun hρ hp => eventually_reading_supported Δ B z ha hal hρ hp)
    (fun hρ hp i => eventually_bounded_reading hD hε hf hs hspin ha (hal i) hρ hp)
  exact hb.cutFamily (NonGaussian.Threshold.reflected hν).1 ha hX hr hsup

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
