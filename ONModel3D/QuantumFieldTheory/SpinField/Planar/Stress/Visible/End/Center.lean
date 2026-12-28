module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Flow

/-! Changing the reflecting sphere. A center x and reciprocal
radius s put the physical window of width r at the origin with
width s r. Its dimension-three coefficient contributes s cubed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (Space BoundedOrbit Band)

def width (s r : Spacing) : Spacing :=
  ⟨s.val * r.val, mul_pos s.property r.property⟩

theorem placeTest_comp (Δ : ℝ) (s r : Spacing) (x y : Point 2) (f : RealTest) :
    placeTest Δ s y (placeTest Δ r x f) =
      placeTest Δ (width s r) (s.val • x + y) f := by
  apply SchwartzMap.ext
  intro z
  obtain ⟨u, hu⟩ := (Dilation.space (width s r)).surjective (z - (s.val • x + y))
  change (width s r).val • u = _ at hu
  have he : (width s r).val • u + (s.val • x + y) = z := by rw [hu, sub_add_cancel]
  rw [← he, placeTest_image Δ (width s r)]
  have hr : (width s r).val • u + (s.val • x + y) = s.val • (r.val • u + x) + y := by
    rw [smul_add, ← mul_smul, add_assoc]
    rfl
  rw [hr, placeTest_image, placeTest_image]
  change _ = (s.val * r.val) ^ (Δ - 3) * _
  rw [Real.mul_rpow s.property.le r.property.le, mul_assoc]

namespace Table

variable {A : Table ι} {B : Table κ}

def center (A : Table ι) (Δ : ℝ) (s : Spacing) (x : Point 2) : Table ι :=
  A.place Δ s (-(s.val • x))

theorem place_comp (A : Table ι) (Δ : ℝ) (s r : Spacing) (x y : Point 2) :
    (A.place Δ r x).place Δ s y =
      A.place Δ (width s r) (s.val • x + y) := by
  have he : placeTest Δ s y ∘ placeTest Δ r x =
      ⇑(placeTest Δ (width s r) (s.val • x + y)) := funext (placeTest_comp Δ s r x y)
  simp only [place, map, Block.map, ← Function.comp_assoc, he]

theorem center_join (A : Table ι) (B : Table κ) (Δ : ℝ) (s : Spacing) (x : Point 2) :
    (A.join B).center Δ s x = (A.center Δ s x).join (B.center Δ s x) :=
  map_join _ A B

theorem place_mul (A : Table ι) (Δ : ℝ) (r : Spacing) (x : Point 2) (u : ℝ) :
    (A.mul u).place Δ r x = (A.place Δ r x).mul u := rfl

theorem center_approx (A : Table ι) (Δ : ℝ) (s r : Spacing) (x : Point 2) :
    (A.approx Δ r x).center Δ s x =
      (A.approx Δ (width s r) 0).mul (s.val ^ (3 : ℝ)) := by
  have he : s.val ^ (3 : ℝ) * (width s r).val ^ (-3 : ℝ) = r.val ^ (-3 : ℝ) := by
    change s.val ^ (3 : ℝ) * (s.val * r.val) ^ (-3 : ℝ) = _
    rw [Real.mul_rpow s.property.le r.property.le, ← mul_assoc, ← Real.rpow_add s.property,
      add_neg_cancel, Real.rpow_zero, one_mul]
  rw [center, approx, approx, place_mul, place_comp, add_neg_cancel]
  simp only [mul, ← mul_assoc, he]

variable [Fintype ι] {v : Space G Δ} {s r : Spacing} {p : ℝ}

theorem centered_error (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ha : A.valid) (hr : s.val * r.val ≤ 1) (hp : 0 ≤ p) (hv : Mode G Δ 3 v)
    (hw : vector G Δ A - v ∈ (Band G Δ p)ᗮ) (x : Point 2) :
    ‖vector G Δ ((A.approx Δ r x).center Δ s x) - s.val ^ (3 : ℝ) • v‖ ≤
      r.val ^ (p-3) * (s.val ^ p * ‖vector G Δ A - v‖) := by
  rw [center_approx, vector_mul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg s.property.le _)]
  refine (mul_le_mul_of_nonneg_left
    (radial_error hc hb ha (r := width s r) hr hp hv hw) (Real.rpow_nonneg s.property.le _)).trans_eq ?_
  change s.val ^ (3:ℝ) * ((s.val * r.val) ^ (p-3) * _) = _
  rw [Real.mul_rpow s.property.le r.property.le, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add s.property, show 3 + (p-3) = p by ring]
  ring

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
