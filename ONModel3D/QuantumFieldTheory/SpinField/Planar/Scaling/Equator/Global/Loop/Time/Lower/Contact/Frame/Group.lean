module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Completion
public import Mathlib.Algebra.Group.Basic

/-! The three rectangle conditions turn the normalized completion table into a commutative group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

variable {A B C D : Type*} {R : A → B → C → D → Prop}

def coordinatesAt (hu : UniqueCompletion R) (hr : Rectangular R) (a₀ : A) (b₀ : B) (c₀ : C) :
    Coordinates R := by
  let e₁ := hu.firstEquiv b₀ c₀
  let e₂ := hu.secondEquiv a₀ c₀
  let e₃ := hu.thirdEquiv a₀ b₀
  let o := hu.value a₀ b₀ c₀
  let S (a b c d : D) := R (e₁.symm a) (e₂.symm b) (e₃.symm c) d
  let F (a b c : D) := hu.value (e₁.symm a) (e₂.symm b) (e₃.symm c)
  have hF (a b c d : D) : F a b c = d ↔ S a b c d :=
    hu.value_eq _ _ _ _
  have hS : Rectangular S :=
    ⟨fun h₁ h₂ h₃ => hr.ab_cd h₁ h₂ h₃, fun h₁ h₂ h₃ => hr.ac_bd h₁ h₂ h₃,
      fun h₁ h₂ h₃ => hr.ad_bc h₁ h₂ h₃⟩
  have h₁ : e₁.symm o = a₀ := e₁.symm_apply_apply a₀
  have h₂ : e₂.symm o = b₀ := e₂.symm_apply_apply b₀
  have h₃ : e₃.symm o = c₀ := e₃.symm_apply_apply c₀
  have first (x : D) : F x o o = x := by
    change hu.value (e₁.symm x) (e₂.symm o) (e₃.symm o) = _
    rw [h₂, h₃]
    exact e₁.apply_symm_apply x
  have second (x : D) : F o x o = x := by
    change hu.value (e₁.symm o) (e₂.symm x) (e₃.symm o) = _
    rw [h₁, h₃]
    exact e₂.apply_symm_apply x
  have third (x : D) : F o o x = x := by
    change hu.value (e₁.symm o) (e₂.symm o) (e₃.symm x) = _
    rw [h₁, h₂]
    exact e₃.apply_symm_apply x
  have ab (x y z : D) : F x y z = F (F x y o) o z := by
    symm
    exact (hF _ _ _ _).mpr (hS.ab_cd ((hF x y o _).mp rfl)
      ((hF (F x y o) o o _).mp (first _)) ((hF x y z _).mp rfl))
  have ac (x y z : D) : F x y z = F (F x o z) y o := by
    symm
    exact (hF _ _ _ _).mpr (hS.ac_bd ((hF x o z _).mp rfl)
      ((hF (F x o z) o o _).mp (first _)) ((hF x y z _).mp rfl))
  have bc (x y z : D) : F x y z = F x o (F o y z) := by
    symm
    exact (hF _ _ _ _).mpr (hS.ad_bc ((hF o y z _).mp rfl)
      ((hF x y z _).mp rfl) ((hF o o (F o y z) _).mp (third _)))
  have middle (x y : D) : F x y o = F x o y :=
    (bc x y o).trans (congrArg (F x o) (second y))
  have left (x y : D) : F o x y = F x y o := by
    rw [ab o x y, second, middle]
  have product (x y z : D) : F x y z = F (F x y o) z o :=
    (ab x y z).trans (middle _ _).symm
  have right (x y z : D) : F x y z = F x (F y z o) o := by
    rw [bc x y z, left, ← middle]
  have inverse (x : D) : ∃ y, F y x o = o := by
    obtain ⟨a,ha⟩ := (hu.first (e₂.symm x) c₀ o).exists
    refine ⟨e₁ a, (hF _ _ _ _).mpr ?_⟩
    change R (e₁.symm (e₁ a)) (e₂.symm x) (e₃.symm o) o
    rwa [e₁.symm_apply_apply, h₃]
  let g : CommGroup D :=
    { mul := fun x y => F x y o
      one := o
      inv := fun x => (inverse x).choose
      mul_assoc := fun x y z => (product x y z).symm.trans (right x y z)
      one_mul := second
      mul_one := first
      inv_mul_cancel := fun x => (inverse x).choose_spec
      mul_comm := fun x y => (left x y).symm.trans ((ac o x y).trans
        (congrArg (fun t => F t x o) (third y))) }
  letI : CommGroup D := g
  refine ⟨g, e₁, e₂, e₃, ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩, ?_⟩
  intro a b c d
  change R a b c d ↔ e₁ a * e₂ b * e₃ c * d⁻¹ = 1
  rw [mul_inv_eq_one]
  change R a b c d ↔ F (F (e₁ a) (e₂ b) o) (e₃ c) o = d
  rw [← product, hF]
  simp only [S, Equiv.symm_apply_apply]

def coordinates [Nonempty A] [Nonempty B] [Nonempty C]
    (hu : UniqueCompletion R) (hr : Rectangular R) : Coordinates R :=
  coordinatesAt hu hr (Classical.choice inferInstance) (Classical.choice inferInstance)
    (Classical.choice inferInstance)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
