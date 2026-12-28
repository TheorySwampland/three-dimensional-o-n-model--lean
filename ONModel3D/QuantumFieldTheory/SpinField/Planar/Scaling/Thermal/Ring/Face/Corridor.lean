module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Mirror
import Mathlib.Tactic.Linarith

/-! Two moving reflection planes for the annular upper bound. Plane
levels are twice the axial coordinate. A starting offset of `21R`
leaves the reflected support outside the radius-`10R` recording shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face

open QFTInfra.LatticeMaximalCorrelation (Normal)
open Lattice.Certificate (Track)

variable {K R : ℕ}

theorem inner_radius (K R : ℕ) {x : Site} (hx : x ∈ (inner K R).image Subtype.val) :
    ‖x - 0‖ ≤ 2 * (R : ℝ) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  rw [sub_zero]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using
    Critical.mem_box_norm.mp (mem_inner.mp hy)

theorem part_radius (K R : ℕ) (j : Index K) {x : Site}
    (hx : x ∈ (part K R j).image Subtype.val) : ‖x - center K R j‖ ≤ 2 * (R : ℝ) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact (near_radius j hy).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two)

private theorem ht_range (n : Normal) {x c : Site} (hx : ‖x - c‖ ≤ 2 * (R : ℝ)) :
    n.ht c - 21 * (R : ℤ) ≤ n.ht x ∧ n.ht x ≤ n.ht c + 21 * (R : ℤ) := by
  have h := (n.ht_bound x c).trans (mul_le_mul_of_nonneg_left
    (show dist x c ≤ 2 * (R : ℝ) by rwa [dist_eq_norm]) zero_le_two)
  have he : |n.ht x - n.ht c| ≤ 2 * (2 * (R : ℤ)) := by exact_mod_cast h
  have := abs_le.mp he
  omega

/-- Reflecting about either starting plane moves the entire support
outside the recording shell about its original center. -/
theorem mirror_far (n : Normal) {x c : Site} {k : ℤ} (hx : ‖x - c‖ ≤ 2 * (R : ℝ))
    (hk : (k - n.ht c).natAbs = 21 * R) : 10 * (R : ℝ) ≤ ‖n.mirror k x - c‖ := by
  have h := dist_triangle c (n.mirror k x) (n.mirror k c)
  rw [n.dist_mirror, ← Int.cast_sub, ← Int.cast_abs, Int.abs_eq_natAbs, hk,
    Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, (n.mirror_isometry k).dist_eq,
    dist_comm c, dist_eq_norm, dist_eq_norm] at h
  linarith only [h, hx, Nat.cast_nonneg (α := ℝ) R]

/-- Advance the two plane levels by one per step in opposite directions.
At step `(K-21)R` they coincide and separate the two original supports. -/
theorem corridor (hK : 32 ≤ K) (_hR : 1 ≤ R) (j : Index K) :
    let A := (inner K R).image Subtype.val
    let D := (part K R j).image Subtype.val
    let c := center K R j
    let δ := (K - 21) * R
    let n := Normal.axis j.1.1
    ∃ p q : ℕ → ℤ, Track n A p ∧ Track n D q ∧
      (∀ x ∈ A, 10 * (R : ℝ) ≤ ‖n.mirror (p 0) x - 0‖) ∧
      (∀ x ∈ D, 10 * (R : ℝ) ≤ ‖n.mirror (q 0) x - c‖) ∧ p δ = q δ ∧
      ((∀ x ∈ A, n.ht x ≤ p δ) ∧ (∀ x ∈ D, p δ ≤ n.ht x) ∨
       (∀ x ∈ A, p δ ≤ n.ht x) ∧ (∀ x ∈ D, n.ht x ≤ p δ)) := by
  intro A D c δ n
  have hδ : δ + 21 * R = K * R := by
    unfold δ
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 21 ≤ K by omega)]
  have hN : (n.ht c).natAbs = 2 * (K * R) := by
    rw [show n = Normal.axis j.1.1 from rfl, Normal.axis_ht, Int.natAbs_mul,
      show c = center K R j from rfl, center_normal]
    rfl
  have ha (x : Site) (hx : x ∈ A) := ht_range n (inner_radius K R hx)
  have hd (x : Site) (hx : x ∈ D) :
      n.ht c - 21 * (R : ℤ) ≤ n.ht x ∧ n.ht x ≤ n.ht c + 21 * (R : ℤ) :=
    ht_range n (part_radius K R j hx)
  have h0 : n.ht 0 = 0 := map_zero _
  have ha' (k : ℤ) (hk : (k - n.ht 0).natAbs = 21 * R) (x : Site) (hx : x ∈ A) :=
    mirror_far n (inner_radius K R hx) hk
  have hd' (k : ℤ) (hk : (k - n.ht c).natAbs = 21 * R) (x : Site) (hx : x ∈ D) :=
    mirror_far n (part_radius K R j hx) hk
  rcases le_total 0 (n.ht c) with hs | hs
  · refine ⟨_, _, Track.right (21 * R) ?_, Track.left (n.ht c - 21 * R) ?_,
      ha' _ (by omega), hd' _ (by omega), by omega, .inl ⟨?_, ?_⟩⟩
    · intro x hx
      have := ha x hx
      omega
    · exact fun x hx => (hd x hx).1
    · intro x hx
      have := ha x hx
      omega
    · intro x hx
      have := hd x hx
      omega
  · refine ⟨_, _, Track.left (-(21 * R)) ?_, Track.right (n.ht c + 21 * R) ?_,
      ha' _ (by omega), hd' _ (by omega), by omega, .inr ⟨?_, ?_⟩⟩
    · intro x hx
      have := ha x hx
      omega
    · exact fun x hx => (hd x hx).2
    · intro x hx
      have := ha x hx
      omega
    · intro x hx
      have := hd x hx
      omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face
