module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry.Kernel

/-! Internal sign symmetry of the physical kernel passes to the marked reading even on collisions. The half turn kills odd moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical.Interaction (Kernel)
open Critical (Spacing)
open Mark
open Stress (magneticExtension)
open Letter.Period.Magnetic.Short (locations units)
open Letter.Period.Magnetic.Short.Free (pins encode_monic)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ} {w : Family}

open Letter.Period.Magnetic.Short.Free (factor permute sign_word same_position)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Recovery.Letter.Restart.Symmetry (Signed)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (Data)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Symmetry (kernel_sign)

variable {Q : FieldLaw 2} (s : Data Q K δ) (ho : Critical.Interaction.OrthogonalLaw Q)

include s ho

theorem law_signed (g : Signed (Fin 2)) (w : Family) :
    moment (law K δ) w = factor ℝ g w * moment (law K δ) (permute g w) := by
  have hu : units (fun x => x^δ) (permute g w) = units (fun x => x^δ) w := by
    change (∏ i, (w.2 i).pin.2.1.val^δ) = (∏ i, (w.2 i).first^δ)
    exact Finset.prod_congr rfl fun i _ => by cases w.2 i <;> rfl
  have hi : Function.Injective (locations (permute g w)) ↔ Function.Injective (locations w) := by
    rw [same_position]
    exact Iff.rfl
  rw [law_entry s.conformal,law_entry s.conformal]
  by_cases h : Function.Injective (locations w)
  · rw [ite_eq_left h,ite_eq_left (hi.mpr h),hu]
    let l := fun i => (w.2 i).pin.2.2
    change _ * K w.1 l _ = _ * (_ * K w.1 (g.perm ∘ l) (locations (permute g w)))
    rw [same_position,kernel_sign s ho g l h]
    exact mul_left_comm (units (fun x => x^δ) w) (factor ℝ g w) _
  rw [ite_eq_right h,ite_eq_right (mt hi.mp h),mul_zero]

theorem law_keeps (g : Signed (Fin 2)) : Keeps (law K δ) g := by
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    have ht : word ℝ (Source.list id m) = AddMonoidAlgebra.single m (1:ℝ) := by
      rw [Source.list_word,Speed.Depth.Radial.Magnetic.Word.Cut.Free.product,Multiset.map_id]
    change law K δ (Mark.sign ℝ g (AddMonoidAlgebra.single m 1)) = law K δ (AddMonoidAlgebra.single m 1)
    rw [← ht,sign_word,map_smul,smul_eq_mul]
    exact (law_signed s ho g _).symm
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul _ _ hy => rw [map_smul,map_smul,map_smul,hy]

theorem law_balanced : Balanced (law K δ) := by
  intro w _ hw
  have ht := law_signed s ho halfTurn.2 w
  have hh : factor ℝ halfTurn.2 w = -1 := by
    have hg (i : Fin 2) : halfTurn.2.sign i = -1 := rfl
    simp only [factor,hg,map_neg,map_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      hw.neg_one_pow]
  have he : word ℝ (permute halfTurn.2 w) = word ℝ w := rfl
  rw [hh,neg_one_mul,moment,moment,he] at ht
  exact eq_zero_of_neg_eq ht.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
