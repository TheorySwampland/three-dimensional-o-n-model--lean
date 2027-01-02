module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Symmetry.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Law

/-! Pass the signed kernel identity to every marked monomial before constructing a physical field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Raw

open Network Network.Flow
open Critical.Interaction (Kernel)
open Mark
open Letter.Period.Magnetic.Short (locations units)
open Letter.Period.Magnetic.Short.Free (factor permute sign_word same_position)
open scoped Classical

variable {K : Kernel 2} {δ : ℝ}
    (hx : Spherical.Moment.Exchangeable K) (hs : Spherical.Moment.Signed K)

include hx hs

theorem word_sign (g : Recovery.Letter.Restart.Symmetry.Spin) (w : Flow.Family) :
    moment (Grade.law K δ) w = Letter.Period.Magnetic.Short.Free.factor ℝ g w * moment (Grade.law K δ) (permute g w) := by
  have hu : units (fun x => x^δ) (permute g w) = units (fun x => x^δ) w := by
    change (∏ i, (w.2 i).pin.2.1.val^δ) = (∏ i, (w.2 i).first^δ)
    exact Finset.prod_congr rfl fun i _ => by cases w.2 i <;> rfl
  rw [Grade.Raw.law_entry hx,Grade.Raw.law_entry hx,same_position,hu]
  by_cases h : Function.Injective (locations w)
  · erw [ite_eq_left h,ite_eq_left h]
    let l := fun i => (w.2 i).pin.2.2
    change _ * K w.1 l _ = _ * (_ * K w.1 (g.perm ∘ l) _)
    erw [hs w.1 g l (locations w)]
    exact mul_left_comm (units (fun x => x^δ) w) (Letter.Period.Magnetic.Short.Free.factor ℝ g w) _
  erw [ite_eq_right h,ite_eq_right h,mul_zero]

theorem law_keeps (g : Recovery.Letter.Restart.Symmetry.Spin) : Keeps (Grade.law K δ) g := by
  intro x
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    have ht : word ℝ (Source.list id m) = AddMonoidAlgebra.single m (1:ℝ) := by
      rw [Source.list_word,Speed.Depth.Radial.Magnetic.Word.Cut.Free.product,Multiset.map_id]
    change Grade.law K δ (Mark.sign ℝ g (AddMonoidAlgebra.single m 1)) =
      Grade.law K δ (AddMonoidAlgebra.single m 1)
    rw [← ht,sign_word,map_smul,smul_eq_mul]
    exact (word_sign (δ := δ) hx hs g _).symm
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul _ _ hy => rw [map_smul,map_smul,map_smul,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Raw
end
