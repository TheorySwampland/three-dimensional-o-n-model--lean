module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Descent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Second

/-!
# Energy bounds and rotation labels for a filtered flux algebra

The level hypothesis supplies local nilpotence. The plane adjoint
then induces the radial form used for the lower energy bound. The
real heat step supplies the upper bound independently.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

open Filter
open scoped Topology

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}
variable {V : ℝ → Submodule ℝ W} {H : ℝ → Form W} {L : Module.End ℝ W}

theorem Levels.energy (hv : A.Levels V) (he : ∀ y, ∃ p, y ∈ V p) (h : A.Law)
    (hb : A.Plane B) (ht : A.Heat H L)
    (hg : ∀ q y, y ∈ V q → ∃ C : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), H r y y ≤ C * r^(-2*q))
    (hx : x ≠ 0) (hp : x ∈ V p) (hd : A.D x = d • x) :
    (d = 0 ∨ 1/2 ≤ d) ∧ d ≤ p :=
  ⟨(hb.radial h (hv.nil he 2)).energy_floor h hv hx hp hd,
    hv.energy_upper h (fun q _ y hy h' hn => ht.degree_le h' hn (hg q y hy)) hx hp hd⟩


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
