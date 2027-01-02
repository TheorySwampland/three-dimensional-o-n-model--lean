module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Boundary.Kernel

/-! A projected response is acted on by the border on the left and by the period on the right. Factor the change of solution by the period defect without dividing by that defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary

open Filter Network
open Chart.Phase (along geometric)
open scoped Topology _root_.Ring

variable {H G W : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup W] [NormedSpace ℝ W]

local notation "Col" => G →L[ℝ] W
local notation "Mtx" => W →L[ℝ] W
local notation "Op" => G →L[ℝ] G
local notation "Act" => (G →L[ℝ] W) →L[ℝ] G →L[ℝ] W

theorem post_unit {K : Mtx} (h : IsUnit K) :
    IsUnit (post (G := G) K) := by
  refine ⟨⟨post K,post K⁻¹ʳ,?_,?_⟩,rfl⟩
  · ext z x
    exact congrArg (fun A : W →L[ℝ] W => A (z x)) (_root_.Ring.mul_inverse_cancel _ h)
  · ext z x
    exact congrArg (fun A : W →L[ℝ] W => A (z x)) (_root_.Ring.inverse_mul_cancel _ h)

def twist (K : Mtx) (D : Act) (M : Op) : Act := post K - (pre M).comp D

theorem twist_apply (K : Mtx) (D : Act) (M : Op) (z : Col) :
    twist K D M z = K.comp z - (D z).comp M := rfl

theorem twist_zero (K : Mtx) (D : Act) : twist K D 0 = post K := by
  ext1 z
  rw [twist_apply,ContinuousLinearMap.comp_zero,sub_zero]
  rfl

def correction (K : Mtx) (D : Act) (M : Op) (z : Col) : Col :=
  K⁻¹ʳ.comp (D ((twist K D M)⁻¹ʳ (K.comp z)))

theorem corrected {K : Mtx} {D : Act} {M : Op} (hK : IsUnit K)
    (hT : IsUnit (twist K D M)) (z : Col) :
    z + (correction K D M z).comp M = (twist K D M)⁻¹ʳ (K.comp z) := by
  let y := (twist K D M)⁻¹ʳ (K.comp z)
  have h : twist K D M y = K.comp z := by
    change (twist K D M * (twist K D M)⁻¹ʳ) (K.comp z) = _
    rw [_root_.Ring.mul_inverse_cancel _ hT]
    rfl
  rw [twist_apply,sub_eq_iff_eq_add] at h
  have hv := congrArg (fun A : Col => K⁻¹ʳ.comp A) h
  have hr (x : Col) : K⁻¹ʳ.comp (K.comp x) = x := by
    ext1 t
    exact congrArg (fun A : W →L[ℝ] W => A (x t)) (_root_.Ring.inverse_mul_cancel _ hK)
  rw [hr,ContinuousLinearMap.comp_add,hr] at hv
  exact hv.symm

theorem solved {K : Mtx} {D : Act} {M : Op} (hK : IsUnit K)
    (hT : IsUnit (twist K D M)) (z : Col) :
    twist K D M (z + (correction K D M z).comp M) = K.comp z := by
  rw [corrected hK hT]
  change (twist K D M * (twist K D M)⁻¹ʳ) (K.comp z) = _
  rw [_root_.Ring.mul_inverse_cancel _ hT]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Boundary
end
