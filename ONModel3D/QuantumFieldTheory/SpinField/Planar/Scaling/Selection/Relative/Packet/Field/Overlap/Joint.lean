module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap.Remainder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Support

/-! The root table is a joint moment of the finite test and a single
output. Its centered part is a signed row. The variation uses the
mean of the absolute test on precisely its own window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical


open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet
open Stress

variable {A : Type} [Fintype A] {r n : ℕ} {J : Channel (width r) A}

def joint (J : Channel (width r) A) (P : Site → Law A) (i : Site)
    (f : (↥(box n) → A) → ℝ) (b : A) :=
  (Law.array (fun z : ↥(region J n i) => P z.val)).mean fun y =>
    f (y ∘ slot J n i) * (J.rule (y ∘ root J n i)).mass b

def center (J : Channel (width r) A) (P : Site → Law A) (i : Site)
    (f : (↥(box n) → A) → ℝ) (b : A) :=
  joint J P i f b - (Law.array (fun z : ↥(box n) => P (i+z.val))).mean f *
    (chances J P 0).mass b

variable [Nonempty A]

theorem joint_total (J : Channel (width r) A) (P : Site → Law A) (i : Site)
    (f : (↥(box n) → A) → ℝ) :
    ∑ b, joint J P i f b = (Law.array (fun z : ↥(box n) => P (i+z.val))).mean f := by
  unfold joint
  rw [← Law.mean_sum _ _ (fun b y => f (y ∘ slot J n i) * (J.rule (y ∘ root J n i)).mass b)]
  simp only [← Finset.mul_sum,Law.total,mul_one]
  exact marginal _ (slot J n i) f

theorem center_zero (J : Channel (width r) A) (P : Site → Law A) (i : Site)
    (f : (↥(box n) → A) → ℝ) : ∑ b, center J P i f b = 0 := by
  simp only [center,sum_sub_distrib,joint_total,← mul_sum,Law.total,mul_one,sub_self]

theorem center_bound (J : Channel (width r) A) (P : Site → Law A) (i : Site)
    (f : (↥(box n) → A) → ℝ) :
    ∑ b, |center J P i f b| ≤
      2 * (Law.array (fun z : ↥(box n) => P (i+z.val))).mean (fun x => |f x|) := by
  let p := Law.array (fun z : ↥(box n) => P (i+z.val))
  let g (x) := |f x|
  have hu (b : A) : |joint J P i f b| ≤ joint J P i g b := by
    unfold joint
    refine (Law.abs_mean_le _ _).trans_eq ?_
    apply congrArg (Law.mean _)
    funext y
    rw [abs_mul,abs_of_pos (Law.positive ..)]
  simp only [center,two_mul]
  refine le_trans (sum_le_sum (g := fun b => joint J P i g b + p.mean g * (chances J P 0).mass b)
    (fun b _ => ?_)) ?_
  · refine (abs_sub ..).trans (add_le_add (hu b) ?_)
    rw [abs_mul,abs_of_pos (Law.positive ..)]
    exact mul_le_mul_of_nonneg_right (p.abs_mean_le f) (Law.positive ..).le
  rw [sum_add_distrib,joint_total,← mul_sum,Law.total,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Overlap
end
