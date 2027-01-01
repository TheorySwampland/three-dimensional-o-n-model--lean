module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Restricted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.MarkStep.Packed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The center chart is legal for each joint measurement, and its sign is the product of the two face signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow
open Mark (negative)
open Mark.Orbit (polarity)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)

variable {κ I : Type} {F : Frame κ} {M : Model F}
    {K τ H r : ℝ} {u : I → Atlas.Space} {x : I} {t ρ : Spacing}

open Patch

theorem legal (hf : Fit F) (z : Anchor (u x)) {g : Graph}
    (h : M.Valid u r {x} g) (hs : M.guard * (M.radius*r) ≤ 1/8) :
    Legal F.protect F.ratio.val (g.place z.pole).2 := by
  refine h.2.1.legal ?_ (Cut.guard hf M) hf.one F.ratio_ge z.norm
  intro i
  obtain ⟨hh,hi⟩ := cap h i
  have hz := dist_triangle (u x) (g.point i) (-z.pole)
  rw [dist_comm (u x) (g.point i)] at hz
  have hm := mul_le_mul_of_nonneg_left hi (zero_le_one.trans M.guard_pos)
  have hm' := le_mul_of_one_le_left (dist_nonneg.trans hh) M.guard_pos
  linarith only [hm,hm',hz,hs,z.length,hh]

theorem pool_sign {J : Type} [Fintype J] (g : J → Graph) :
    polarity negative (pool g).word = ∏ j, polarity negative (g j).word := by
  unfold polarity
  rw [← Equiv.prod_comp (position g),Fintype.prod_sigma]
  simp only [pool_item]

theorem joint_sign (z : Anchor (u x)) (t ρ : Spacing)
    (i : Fin F.ends.count) (y : M.Label u r {x}) :
    polarity negative (joint ρ t z i y).word =
      polarity negative y.val.word * (-1:ℝ)^(F.ends.outer i).size := by
  rw [joint,Patch.union,pool_sign,Fintype.prod_bool]
  change polarity negative (image z ρ t (F.ends.outer i)).word *
    polarity negative y.val.word = _
  rw [Unroll.sign_image,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
