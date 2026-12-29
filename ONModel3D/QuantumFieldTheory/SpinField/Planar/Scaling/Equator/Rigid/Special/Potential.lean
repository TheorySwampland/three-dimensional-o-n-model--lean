module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Probe

/-! A compact stream with a chosen velocity near each marked site.
The same three lattice averages enter every leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical QFTInfra.Foundation
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Ward
open Trace.Difference (Tensor)

variable {n : ℕ}

def atom (H : ℕ) (z : Site) (v : Point 2) (i j : Fin 3) (y : Site) : ℝ :=
  v i / 4 * Contact.flux (H+2) j (y-z)

def tensor (H : ℕ) (x : Fin n → Site) (v : Fin n → Point 2) : Tensor :=
  fun i j y => ∑ k, atom H (x k) (v k) i j y

def extension (b : Spacing) (H M r : ℕ) (x : Fin n → Site) (v : Fin n → Point 2) :
    Stokes.Potential :=
  Stream.extend b M (Stream.soft r (tensor H x v))

def Affine (H : ℕ) (z : Site) (v : Point 2) (F : Tensor) : Prop :=
  ∀ i j y, y-z ∈ box H →
    F i j y = F i j z + v i / 4 * ((y j:ℝ) - z j)

theorem tensor_radial (b : Spacing) (H : ℕ) (x : Fin n → Site) :
    tensor H x (Detector.point b ∘ x) = Stream.word b H x := rfl

theorem extension_radial (a b : Spacing) (h : ℝ) (M r : ℕ) (x : Fin n → Site) :
    extension b (Discrete.Cover.wordRadius a h) M r x (Detector.point b ∘ x) =
      Stream.main a b h M r x := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
