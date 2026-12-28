module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
public import Mathlib.Data.Fin.Tuple.Basic

/-! The enlarged endpoint sets in the original finite volume. The
patches cover the entire wired outer layer, including its corners. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face

/-- The enlarged inner box. -/
def inner (K R : ℕ) : Finset ↥(box (K * R)) :=
  Finset.univ.filter fun x => x.val ∈ box (2 * R)

/-- Everything from the face at radius `(K-1)R` to the outer boundary. -/
def outer (K R : ℕ) : Finset ↥(box (K * R)) :=
  Finset.univ.filter fun x => x.val ∉ box ((K - 1) * R - 1)

/-- A signed normal and two transverse grid positions. -/
abbrev Index (K : ℕ) := (Fin 3 × Bool) × (Fin 2 → Fin (K + 1))

/-- Grid spacing is `2R`, starting at the negative edge. -/
def coordinate (K R : ℕ) (a : Fin (K + 1)) : ℤ :=
  ((a.val * (2 * R) : ℕ) : ℤ) - (K * R : ℕ)

def center (K R : ℕ) (j : Index K) : Site :=
  Fin.insertNth (α := fun _ => ℤ) j.1.1
    (if j.1.2 then ((K * R : ℕ) : ℤ) else -((K * R : ℕ) : ℤ))
    (fun i => coordinate K R (j.2 i))

/-- Clip the radius-`R` box about the center to the wired outer layer. -/
def part (K R : ℕ) (j : Index K) : Finset ↥(box (K * R)) :=
  (outer K R).filter fun x => x.val - center K R j ∈ box R

variable {K R : ℕ} {x : ↥(box (K * R))}

theorem mem_inner : x ∈ inner K R ↔ x.val ∈ box (2 * R) := by
  simp only [inner, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_outer : x ∈ outer K R ↔ x.val ∉ box ((K - 1) * R - 1) := by
  simp only [outer, Finset.mem_filter, Finset.mem_univ, true_and]

theorem inner_nonempty (K R : ℕ) : (inner K R).Nonempty := by
  have h (n : ℕ) : (0 : Site) ∈ box n := by
    rw [Critical.mem_box_norm, norm_zero]
    exact Nat.cast_nonneg _
  exact ⟨⟨0, h _⟩, mem_inner.mpr (h _)⟩

theorem disjoint (hK : 32 ≤ K) (hR : 1 ≤ R) : Disjoint (inner K R) (outer K R) := by
  refine Finset.disjoint_left.mpr fun x hx ho => mem_outer.mp ho ?_
  have hlt := Nat.mul_lt_mul_of_pos_right (show 2 < K - 1 by omega) hR
  apply Critical.mem_box_norm.mpr
  exact (Critical.mem_box_norm.mp (mem_inner.mp hx)).trans
    (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hlt))

theorem card (K : ℕ) : (Fintype.card (Index K) : ℝ) = patches K := by
  simp [Index, patches]

theorem subset (K R : ℕ) (j : Index K) : part K R j ⊆ outer K R :=
  Finset.filter_subset _ _

theorem near_radius (j : Index K) (hx : x ∈ part K R j) :
    ‖x.val - center K R j‖ ≤ (R : ℝ) :=
  Critical.mem_box_norm.mp (Finset.mem_filter.mp hx).2

theorem near (_hK : 32 ≤ K) (_hR : 1 ≤ R) (j : Index K) (hx : x ∈ part K R j) :
    ‖x.val - center K R j‖ ≤ 2 * (R : ℝ) :=
  (near_radius j hx).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) one_le_two)

theorem center_normal (K R : ℕ) (j : Index K) : (center K R j j.1.1).natAbs = K * R := by
  rw [center, Fin.insertNth_apply_same]
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

theorem far (_hK : 32 ≤ K) (_hR : 1 ≤ R) (j : Index K) :
    ∃ i, (K - 1) * R ≤ (center K R j i).natAbs :=
  ⟨j.1.1, (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_eq (center_normal K R j).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face
