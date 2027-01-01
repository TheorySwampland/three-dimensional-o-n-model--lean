module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Chain

/-! The product between direct and reflected plates equals the radial inner product with the moving leg coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
  (Hall point labels point_pair Data unit_inv)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

theorem centers (x y : Label) (τ σ : Spacing) :
    (fun i => ((join (reverse x τ) (direct y σ)).2 i).center) =
      Fin.append x.val.outer y.val.point := by
  funext i
  change Fin (x.val.length + y.val.length) at i
  cases i using Fin.addCases <;>
    simp only [join,reverse,direct,plate,exposed,Pattern.direct,Fin.append_left,Fin.append_right] <;> rfl

theorem colors (x y : Label) (τ σ : Spacing) :
    (fun i => ((join (reverse x τ) (direct y σ)).2 i).color) =
      Fin.append x.val.label y.val.label := by
  funext i
  change Fin (x.val.length + y.val.length) at i
  cases i using Fin.addCases <;>
    simp only [join,reverse,direct,plate,exposed,Pattern.direct,Fin.append_left,Fin.append_right] <;> rfl

theorem leg_prod (x y : Label) (τ σ : Spacing) :
    (∏ i, ((join (reverse x τ) (direct y σ)).2 i).first^δ) =
      mass δ x τ * mass δ y σ := by
  unfold join
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  change (∏ _ : Fin x.val.length, τ.val^δ) * (∏ _ : Fin y.val.length, σ.val^δ) = _
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  rfl

theorem plate_pair (s : Data Q K δ) (x y : Label) (τ σ : Spacing) :
    view (law K δ) (reverse x τ) (word ℝ (direct y σ)) =
      reflected δ x τ * ⟪point K δ x,mass δ y σ • point K δ y⟫ := by
  have hw : Mark.Interior (join (reverse x τ) (direct y σ)) := by
    refine ⟨Plain.join (fun _ => rfl) (fun _ => rfl),?_⟩
    rw [centers]
    exact x.val.joint_distinct y.val
  rw [Mark.view_word,law_word s.conformal hw,centers,colors,leg_prod,reflected,
    real_inner_smul_right,point_pair s.conformal]
  rw [mul_assoc,mul_assoc,mul_left_comm (x.val.scale δ),mul_inv_cancel_left₀
    (x.val.scale_pos δ).ne']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
