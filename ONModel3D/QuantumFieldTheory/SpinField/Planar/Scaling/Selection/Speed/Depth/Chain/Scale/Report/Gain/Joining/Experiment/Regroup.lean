module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Finer

/-! Regroup the real daughter observations on a full central box. This compares the complete reader functions on the original field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Domain

open Critical Reference
open Translation.Placement (Outer Decoder Index install finer tests)
open Reading (groupedReader regroup grouped_read)
open Recovery.Smooth.Exterior.Ball (values)
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B] {W : Reader A} {Y : Reader B}
    {n N : ℕ} {Δ : ℝ} {μ : FieldLaw 2} {Z : Finset Site} {a : Decoder Index A}

theorem regroup_finer (h : Z ⊆ box N) (o : Outer μ Y n N Z)
    (ha : ∀ ω, a.law (values tests ω) = W.law ω) (Δ : ℝ) (m : ℕ) :
    regroup (finer Δ m 1 o a) m = (groupedReader W Δ m).sensor := by
  have he : (regroup (finer Δ m 1 o a) m).read = (groupedReader W Δ m).sensor.read := by
    funext ω z
    rw [grouped_read]
    exact congrArg UniqueCFT.Report.Law.array (funext fun _ => finer_box h o ha 1 _ _)
  generalize regroup (finer Δ m 1 o a) m = P at he ⊢
  generalize (groupedReader W Δ m).sensor = V at he ⊢
  cases P
  cases V
  congr

theorem regroup_install (h : Z ⊆ box N) {m : ℕ}
    (o : Outer μ (groupedReader W Δ m) n N Z)
    (ha : ∀ ω, a.law (values tests ω) = W.law ω) :
    regroup (finer Δ m 1 o a) m = install o :=
  (regroup_finer h o ha Δ m).trans (install_box h o).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Domain
end
