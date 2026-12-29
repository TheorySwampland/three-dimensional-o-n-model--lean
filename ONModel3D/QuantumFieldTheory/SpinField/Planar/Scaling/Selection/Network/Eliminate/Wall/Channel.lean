module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall

open Critical Stress.Fixed MeasureTheory
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Ring RealInnerProductSpace

/-- The lattice transfer uses bounded Borel functions supported in a
closed cube. The bound is allowed to vary with the lattice spacing. -/
def window (r : ℕ) : Submodule ℝ Observable where
  carrier := {F | IsBoundedObservable F ∧ DependsOn F (box r : Set Site)}
  zero_mem' := ⟨.of_continuous continuous_const, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro F G ⟨hF,hf⟩ ⟨hG,hg⟩
    exact ⟨hF.add hG,fun _ _ e => congrArg₂ (· + ·) (hf e) (hg e)⟩
  smul_mem' := by
    rintro c F ⟨hF,hf⟩
    exact ⟨hF.smul c,fun _ _ e => congrArg (c * ·) (hf e)⟩

abbrev Test (r : ℕ) := ↥(window r)
abbrev Outer := {G : Observable // IsBoundedObservable G}

variable {Q : FieldLaw 2} {Δ : ℝ} {W : Submodule ℝ (space Q Δ)}
    {r : ℕ} {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W)
    (ν : ProbabilityMeasure (SpinConfiguration 2))

def entry (r : ℕ) (G : Outer) : Test r →ₗ[ℝ] ℝ where
  toFun X := ∫ σ, G.val σ * X.val σ ∂ν.toMeasure
  map_add' X Y := by
    simp only [Submodule.coe_add,Pi.add_apply,mul_add]
    exact integral_add ((G.property.mul X.property.1).integrable ν)
      ((G.property.mul Y.property.1).integrable ν)
  map_smul' a X := by
    simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_left_comm (G.val _) a,
      integral_const_mul,RingHom.id_apply]

def column (F : κ → Test r) : W →ₗ[ℝ] Test r := e.toBasis.constr ℝ F

def row (r : ℕ) (G : κ → Outer) : Test r →ₗ[ℝ] W :=
  ∑ i, (entry ν r (G i)).smulRight (e i)

variable (F : κ → Test r) (G : κ → Outer)

theorem column_basis (j : κ) : column e F (e j) = F j := e.toBasis.constr_basis ℝ F j

theorem column_apply (x : W) : column e F x = ∑ i, ⟪e i,x⟫ • F i := by
  simp only [column,Module.Basis.constr_apply_fintype,Module.Basis.equivFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply]

theorem row_apply (X : Test r) :
    row e ν r G X = ∑ i, (∫ σ, (G i).val σ * X.val σ ∂ν.toMeasure) • e i := by
  simp only [row,LinearMap.sum_apply,LinearMap.smulRight_apply]
  rfl

variable [FiniteDimensional ℝ W]

def channel : W →L[ℝ] W := ((row e ν r G).comp (column e F)).toContinuousLinearMap

theorem channel_entry (i j : κ) :
    ⟪e i,channel e ν F G (e j)⟫ = ∫ σ, (G i).val σ * (F j).val σ ∂ν.toMeasure := by
  classical
  change ⟪e i,row e ν r G (column e F (e j))⟫ = _
  rw [column_basis,row_apply]
  rw [inner_sum,Finset.sum_eq_single i]
  · rw [real_inner_smul_right (e i) (e i),e.inner_eq_ite,ite_eq_left rfl,mul_one]
  · intro k _ hki
    rw [real_inner_smul_right (e i) (e k),e.inner_eq_ite,ite_eq_right (Ne.symm hki),mul_zero]
  simp

/-- The actual subtraction uses the cross Gram on this lattice. -/
def erase : Test r →ₗ[ℝ] Test r :=
  1 - (column e F).comp (((channel e ν F G)⁻¹ʳ).toLinearMap.comp (row e ν r G))

theorem erase_apply (X : Test r) :
    erase e ν F G X = X - column e F ((channel e ν F G)⁻¹ʳ (row e ν r G X)) := rfl

theorem erase_pair (hu : IsUnit (channel e ν F G)) (X : Test r) :
    row e ν r G (erase e ν F G X) = 0 := by
  have hh : channel e ν F G ((channel e ν F G)⁻¹ʳ (row e ν r G X)) = row e ν r G X :=
    congrArg (fun T : W →L[ℝ] W => T (row e ν r G X)) (Ring.mul_inverse_cancel _ hu)
  rw [erase_apply,map_sub,sub_eq_zero]
  exact hh.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
end
