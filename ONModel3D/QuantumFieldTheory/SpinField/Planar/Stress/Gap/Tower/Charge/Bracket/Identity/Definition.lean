module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
public import Mathlib.Analysis.Calculus.VectorField

/-!
# Transport of the cutoff in the charge bracket
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open QFTInfra.Foundation QFTInfra.CFT Filter
open WardFlux (jac)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {V W : Point 2 → Point 2} {g : Point 2 → ℝ}

def transport (V : Point 2 → Point 2) (g : Point 2 → ℝ) (x : Point 2) : ℝ :=
  fderiv ℝ g x (V x)

theorem transport_smooth (hV : ContDiff ℝ ∞ V) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (transport V g) :=
  (hg.fderiv_right (m := ∞) (by simp)).clm_apply hV

theorem bracket_smooth (hV : ContDiff ℝ ∞ V) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (VectorField.lieBracket ℝ V W) :=
  hV.lieBracket_vectorField hW (by simp)

theorem transport_support (V : Point 2 → Point 2) (g : Point 2 → ℝ) :
    tsupport (transport V g) ⊆ tsupport (fderiv ℝ g) := by
  refine closure_mono fun x hx he => hx ?_
  change fderiv ℝ g x = 0 at he
  rw [transport, he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
