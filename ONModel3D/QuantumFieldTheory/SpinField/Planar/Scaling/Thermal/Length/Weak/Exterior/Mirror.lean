module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face.Corridor

/-! A face patch is separated from the observation by a plane at a prescribed distance from the center. The mirror of the patch lies outside its own conditioning annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Thermal.Ring

namespace Exterior

variable {K R : ℕ}

def Side (n : Normal) (k : ℤ) (A D : Finset Site) : Prop :=
  ((∀ x ∈ A, n.ht x ≤ k) ∧ (∀ x ∈ D, k ≤ n.ht x)) ∨
  ((∀ x ∈ A, k ≤ n.ht x) ∧ (∀ x ∈ D, n.ht x ≤ k))

private theorem range (n : Normal) {x c : Site} (h : ‖x - c‖ ≤ 2 * (R:ℝ)) :
    n.ht c - 4 * (R:ℤ) ≤ n.ht x ∧ n.ht x ≤ n.ht c + 4 * (R:ℤ) := by
  have hu := (n.ht_bound x c).trans (mul_le_mul_of_nonneg_left
    (show dist x c ≤ 2 * (R:ℝ) by rwa [dist_eq_norm]) zero_le_two)
  have he : |n.ht x - n.ht c| ≤ 2 * (2 * (R:ℤ)) := by exact_mod_cast hu
  have := abs_le.mp he
  omega

private theorem far (n : Normal) {x c : Site} {k : ℤ} (hx : ‖x-c‖ ≤ 2 * (R : ℝ))
    (hk : 21 * R ≤ (k - n.ht c).natAbs) : 10 * (R : ℝ) ≤ ‖n.mirror k x - c‖ := by
  have h := dist_triangle c (n.mirror k x) (n.mirror k c)
  rw [n.dist_mirror, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs,Int.cast_natCast,
    (n.mirror_isometry k).dist_eq,dist_comm c,dist_eq_norm,dist_eq_norm] at h
  have he : 21 * (R : ℝ) ≤ (↑(k - n.ht c).natAbs:ℝ) := by exact_mod_cast hk
  linarith only [h,hx,he,Nat.cast_nonneg (α := ℝ) R]

theorem plane (hK : 32 ≤ K) (R : ℕ) (j : Face.Index K) :
    let A := (Face.inner K R).image Subtype.val
    let D := (Face.part K R j).image Subtype.val
    let c := Face.center K R j
    let n := Normal.axis j.1.1
    ∃ k : ℤ, k.natAbs = 21*R ∧ Side n k A D ∧
      ∀ x ∈ D, 10 * (R:ℝ) ≤ ‖n.mirror k x - c‖ := by
  intro A D c n
  have hc : (n.ht c).natAbs = 2 * (K*R) := by
    rw [show n = Normal.axis j.1.1 from rfl,Normal.axis_ht,Int.natAbs_mul,
      show c = Face.center K R j from rfl,Face.center_normal]
    rfl
  have ha (x) (hx : x ∈ A) := range n (Face.inner_radius K R hx)
  have hd (x) (hx : x ∈ D) : n.ht c - 4*(R:ℤ) ≤ n.ht x ∧ n.ht x ≤ n.ht c + 4*(R:ℤ) :=
    range n (Face.part_radius K R j hx)
  have h := Nat.mul_le_mul_right R hK
  have h₀ : n.ht 0 = 0 := map_zero _
  rcases le_total 0 (n.ht c) with hpos|hneg
  · refine ⟨21 * R,by omega,Or.inl ⟨fun x hx => ?_,fun x hx => ?_⟩,
      fun x hx => far n (Face.part_radius K R j hx) ?_⟩
    · have := ha x hx
      omega
    · have := hd x hx
      omega
    · omega
  · refine ⟨-(21 * R),by omega,Or.inr ⟨fun x hx => ?_,fun x hx => ?_⟩,
      fun x hx => far n (Face.part_radius K R j hx) ?_⟩
    · have := ha x hx
      omega
    · have := hd x hx
      omega
    · omega

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
