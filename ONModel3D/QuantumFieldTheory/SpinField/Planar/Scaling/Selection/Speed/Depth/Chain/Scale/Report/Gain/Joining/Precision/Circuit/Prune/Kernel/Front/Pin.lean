module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Kernel.Price

/-! Fix the scalar paid by an ordinary magnetic pin and by each finite front template before any mesh is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open Finset Real
open Network.Flow.Mark (Book)
open Product (aperture)
open scoped Classical

variable {κ : Type} [Fintype κ]

def pinPrice (b : Book κ) (δ ℓ cost : ℝ) :=
  (aperture b)⁻¹ ^ δ / ℓ * exp (cost/2)

def frontPrice (b : Book κ) (δ ℓ cost : ℝ) (j : κ) :=
  ∑ w : (b.inner j).support, |b.inner j w.val| * pinPrice b δ ℓ cost ^ w.val.val.length

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
