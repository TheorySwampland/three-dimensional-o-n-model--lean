module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-! One dyadic annulus with a uniform protection probability. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing

open NonGaussian NonGaussian.Bridge Threshold
open Stress.Fixed.Gap.Arm.Tail
open Stress.Fixed.Construction.WallGate

/-- A single aspect ratio suffices for all dyadic scales, finite
volumes, centres and radius profiles. -/
theorem bound (ht : Current.BoundedTwist) :
    ∃ L : ℕ, 10 ≤ L ∧ ∀ (i : ℕ) (Λ : Finset Site) (z : Site) (q : ↥Λ → ℝ),
      0 ≤ q → q ≤ 1 →
      let g := freeGraph betaChi_pos.le Λ
      FK.total g.left g.right (g.weaken q)
          (Colour.Across g (fun x => x.val - z ∈ box (10 * 2^i))
            (fun x => x.val - z ∉ box (L * 2^i))) ≤
        (1/4 : ℝ) * FK.total g.left g.right (g.weaken q) (fun _ => True) := by
  obtain ⟨M,hM,hm⟩ := Thin.smallCross ht (1 / 8) (by norm_num)
  let L := M * 10
  have hL : 10 ≤ L := by unfold L; omega
  refine ⟨L,hL,?_⟩
  intro i Λ z q _ hq
  let s := 10 * 2^i
  let R := L * 2^i
  let S := Λ.filter fun x => x - z ∈ box s
  let T := Λ.filter fun x => x - z ∉ box R
  have hs : 0 < s := by unfold s; positivity
  have hR : s ≤ R := Nat.mul_le_mul_right _ hL
  have hS (x : Site) (hx : x ∈ S) := Critical.mem_box_norm.mp (Finset.mem_filter.mp hx).2
  have hT (x : Site) (hx : x ∈ T) : (R : ℝ) < ‖x - z‖ :=
    lt_of_not_ge fun h => (Finset.mem_filter.mp hx).2 (Critical.mem_box_norm.mpr h)
  have hle : (s : ℝ) ≤ R := Nat.cast_le.mpr hR
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun x hx hy =>
    (hT x hy).not_ge ((hS x hx).trans hle)
  have hc := hm s R hs (by unfold s R L; rw [Nat.mul_assoc]) z Λ S T hS
    (fun x hx => (hT x hx).le)
  have hr : (0 : ℝ) < R := Nat.cast_pos.mpr (hs.trans_le hR)
  have hsmall : Real.sqrt ((s : ℝ) / R) ≤ 1 :=
    (Real.sqrt_le_sqrt ((div_le_one hr).mpr hle)).trans_eq Real.sqrt_one
  have hu : Angle.UniformCross Λ S T (1/8) := fun t h =>
    (hc t h).trans (mul_le_of_le_one_right (by norm_num) hsmall)
  have h := of_uniform hd hu hq
  have h₁ (x : ↥Λ) : x.val ∈ S ↔ x.val - z ∈ box s := by simp [S]
  have h₂ (x : ↥Λ) : x.val ∈ T ↔ x.val - z ∉ box R := by simp [T]
  simpa only [h₁, h₂, show 2 * (1/8 : ℝ) = 1/4 by norm_num] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Crossing
end
