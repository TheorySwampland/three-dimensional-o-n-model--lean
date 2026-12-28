module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral.Compare

/-! A common intermediate statement for reading the product
comparison on rounded meshes and on exact integer dilates. The
two clusters are still arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open UniqueCFT.Kelvin (positions positions_twice)

def Joint (ν : State) (S : LatticeFamily) (p : RealTest) (m : ℕ) : Prop :=
  ∀ P ∈ clusterLaws ν S p, 0 < line P 1 → ∀ Q ∈ clusterLaws ν S p, 0 < line Q 1 →
    ∀ x y : Config 2 (m+m), Surface x → Surface y →
      entry P (positions x) * entry Q y = entry P (positions y) * entry Q x

def Family (ν : State) (S : LatticeFamily) (p : RealTest) : Prop := ∃ᶠ m in atTop, Joint ν S p m

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    {m : ℕ} {x y : Config 2 (m+m)}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

include hν hS hp

theorem Compare.joint (h : Compare ν m) : Joint ν S p m :=
  fun _ hP hu _ hQ hv _ _ => h.cross hν (Visible.samples hν hS hp hu hP)
    (Visible.samples hν hS hp hv hQ)

theorem Test.family (h : Test ν) : Family ν S p := h.mono fun _ hm => hm.joint hν hS hp

theorem Joint.mirror (h : Joint ν S p m) (hP : P ∈ clusterLaws ν S p) (hu : 0 < line P 1)
    (hx : Surface x) : entry P (positions x) = entry P x := by
  have ha := Visible.samples hν hS hp hu hP
  have he := h P hP hu P hP hu x _ hx hx.inverse
  rw [positions_twice, ← sq, ← sq] at he
  exact (sq_eq_sq₀ (nonnegative hν ha hx.inverse.1) (nonnegative hν ha hx.1)).mp he

theorem Joint.product (h : Joint ν S p m)
    (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)
    (hu : 0 < line P 1) (hv : 0 < line Q 1) (hx : Surface x) (hy : Surface y) :
    entry P x * entry Q y = entry P y * entry Q x := by
  have he := h P hP hu Q hQ hv x y hx hy
  rwa [h.mirror hν hS hp hP hu hx, h.mirror hν hS hp hP hu hy] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Neutral
end
