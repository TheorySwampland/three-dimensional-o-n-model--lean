module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Map
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Column.Coefficient

/-! An invariant weighted sum tests a signed image of a finite family. The image need not remain in the enumeration, and repeated labels need not have distinct coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} (R : Rigid) {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}

theorem weighted {ι α : Type} [Fintype ι] (w w₁ c : ι → ℝ)
    (x y : ι → α) (s : ℝ) (p q : ι → ℝ)
    (hc : ∀ i, c i * c i = 1)
    (hw : ∀ f : α → ℝ, (∑ i, w i * (c i * f (x i))) = ∑ i, w₁ i * f (y i))
    (hp : ∀ i j, x i = x j → c i * p i = c j * p j)
    (hq : ∀ i j, y i = y j → q i = q j)
    (he : ∀ i j, x i = y j → p i = s * c i * q j) :
    (∑ i, w i * p i) = s * ∑ i, w₁ i * q i := by
  let f (k : α) :=
    if h : ∃ j, y j = k then s * q h.choose
    else if h : ∃ i, x i = k then c h.choose * p h.choose else 0
  have hf (i : ι) : f (y i) = s * q i := by
    have h : ∃ j, y j = y i := ⟨i,rfl⟩
    unfold f
    rw [dite_eq_left h,hq h.choose i h.choose_spec]
  have hg (i : ι) : p i = c i * f (x i) := by
    by_cases h : ∃ j, y j = x i
    · obtain ⟨j,hj⟩ := h
      rw [← hj,hf,he i j hj.symm,mul_assoc,mul_left_comm s]
    have hh : ∃ j, x j = x i := ⟨i,rfl⟩
    unfold f
    rw [dite_eq_right h,dite_eq_left hh,hp hh.choose i hh.choose_spec,
      ← mul_assoc,hc,one_mul]
  refine (sum_congr rfl fun i _ => congrArg (w i * ·) (hg i)).trans ((hw f).trans ?_)
  rw [mul_sum]
  exact sum_congr rfl fun i _ => by rw [hf,mul_left_comm]

theorem signs (g : Group3) (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2) :
    polarity g.2 w = ∏ i ∈ nodes w, if i.marks = 0 then g.2.sign i.pin.2.2 else 1 := by
  rw [nodes,prod_image (Mark.Tree.injective hf.one F.ratio_ge hw).injOn]
  rfl

theorem signs_eq (g : Group3) (hf : Fit F) (hw : Legal F.protect F.ratio.val w.2)
    (hv : Legal F.protect F.ratio.val v.2) (he : nodes w = nodes v) :
    polarity g.2 w = polarity g.2 v := by
  rw [signs g hf hw,signs g hf hv,he]

theorem unturn (g : Group3) {A B : Finset Item}
    (he : A.image (Cube.item g) = B.image (Cube.item g)) : A = B :=
  image_injective (Cube.injective g) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
