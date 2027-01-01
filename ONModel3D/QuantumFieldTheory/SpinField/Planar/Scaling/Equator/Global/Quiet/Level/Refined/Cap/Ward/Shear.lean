module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Divergence
import Mathlib.Tactic.NormNum

/-! A spin-two axial component has a conserved column. Its transverse
entries are the angular derivatives of the axial vector divided by two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Component

open Critical
open Stress.Insertion.Radial (Primary angles turnZ K₀ planeFrame plane_orthogonal plane_mulVec plane)
open Equator.Rigid (normalizedKernel)
open QFTInfra.CFT (axis)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (T : Component Q Δ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "A" => angles T.system.geometry.conformal T.system.geometry.bounded 3

def element : Primary K₁ Δ 3 := ⟨T.vector,T.eigen,T.lowest⟩

def first := (A).X T.element

def second := (A).Y T.element

def Shear : Prop := (A).C T.element = (6:ℝ) • T.element

theorem still : (A).Z T.element = 0 := by
  have hz := (turnZ T.system.geometry.conformal T.system.geometry.bounded 3).velocity T.element
  refine hz.unique ((hasDerivAt_const 0 T.element).congr_of_eventuallyEq ?_)
  refine Filter.Eventually.of_forall fun t => Subtype.ext ?_
  exact T.fixed _ (plane_orthogonal (by decide : (1:Fin 3) ≠ 2) (-t)) (by
    rw [plane_mulVec]
    simp [plane,axis])

theorem divergence (h : T.Shear) (f : Stress.Insertion.Radial.Raw) :
    2 * ⟪T.vector,K₀ K₁ Δ 0 f⟫ + ⟪T.first.val,K₀ K₁ Δ 1 f⟫ +
      ⟪T.second.val,K₀ K₁ Δ 2 f⟫ = 0 := by
  let q : Fin 3 → Primary K₁ Δ 3 := ![(2:ℝ) • T.element,T.first,T.second]
  have he : (A).L (q 0,q 1,q 2) = (-(3:ℝ)) • (q 0,q 1,q 2) := by
    have hc : (A).C T.element = ((2:ℝ)*(2+1)) • T.element := by
      norm_num
      exact h
    have ha := Conserved.axial_first (A) hc T.still
    change (A).L (((2:ℝ)*(2-1)) • T.element, ((2:ℝ)-1) • T.first, ((2:ℝ)-1) • T.second) =
      (-((2:ℝ)+1)) • (((2:ℝ)*(2-1)) • T.element, ((2:ℝ)-1) • T.first, ((2:ℝ)-1) • T.second) at ha
    rw [show (2:ℝ)-1=1 by norm_num,show (2:ℝ)+1=3 by norm_num,mul_one,one_smul,one_smul] at ha
    exact ha
  have hd := Conserved.null_column T.system.geometry.conformal T.system.geometry.bounded q he f
  rw [Fin.sum_univ_three] at hd
  change ⟪((2:ℝ) • T.element).val,K₀ K₁ Δ 0 f⟫ + _ + _ = 0 at hd
  rw [Submodule.coe_smul_of_tower,real_inner_smul_left] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Component
end
