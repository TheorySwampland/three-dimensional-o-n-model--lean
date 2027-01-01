module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Synthesis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Orbit.Projection

/-! Insertion of the true inverse pairing preserves the physical identification through any number of cuts. -/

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

open scoped Ring

namespace Layout

variable [Fintype κ] (q : Layout F)
    {u : Mark.Space ℝ} {v : Hall K δ}
    {D : Module.End ℝ (κ → ℝ)} (s : Data Q K δ) (hB : 1 < F.ratio.val)
    (hd : ∀ y, Mark.gram F (law K δ) (D y) = y)

def scene (q : Layout F) (K : Kernel 2) (δ : ℝ) :=
  Cut.scene (radial K δ F.ratio.val) (labels K δ) (q.c δ) (q.d δ)

include s hB hd

theorem unit : IsUnit (Cut.gram (labels K δ) (q.c δ) (q.d δ)) := by
  have hi : Function.Injective (Mark.gram F (law K δ)) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (fun x => ⟨D x,hd x⟩)
  refine ⟨⟨_,LinearMap.toContinuousLinearMap D,?_,?_⟩,rfl⟩
  · exact ContinuousLinearMap.ext fun x => (q.gram s hB (D x)).symm.trans (hd x)
  refine ContinuousLinearMap.ext fun x => hi ?_
  exact (hd _).trans (q.gram s hB x).symm

theorem dual (p : κ → ℝ) :
    D p = (Cut.gram (labels K δ) (q.c δ) (q.d δ))⁻¹ʳ p := by
  have hi : Function.Injective (Mark.gram F (law K δ)) :=
    OrzechProperty.injective_of_surjective_endomorphism _ (fun x => ⟨D x,hd x⟩)
  apply hi
  rw [hd,q.gram s hB]
  exact (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (q.unit s hB hd)) p).symm

theorem subtract (h : Tracks K δ F.ratio u v) :
    Tracks K δ F.ratio ((Mark.panel F (law K δ) D hd).rest u)
      (v - (q.scene K δ).f ((q.scene K δ).g v)) := by
  change Tracks _ _ _ (u - Mark.fill (Mark.column F ℝ) (D (Mark.top F (law K δ) u))) _
  rw [q.probe h,q.dual s hB hd]
  exact h.sub (q.fill s hB _)

theorem propagate (h : Tracks K δ F.ratio u v) (n : ℕ) :
    Tracks K δ F.ratio ((Mark.panel F (law K δ) D hd).marked n u)
      ((q.scene K δ).chain n v) := by
  induction n generalizing u v with
  | zero =>
    rw [Cut.Mark.chain_zero,Mark.Chain.marked,Renew.marked,pow_zero,mul_one]
    exact h.step
  | succ n ih =>
    have hh := ih (q.subtract s hB hd h.step)
    rw [Cut.Mark.chain_eq] at hh ⊢
    simp only [Mark.Chain.marked,Renew.marked,pow_succ,← mul_assoc,mul_apply_eq_comp]
    exact hh

end Layout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
