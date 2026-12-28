module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face.Definition
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring

/-! A cover of the enlarged wired end by `6 (K+1)²` nonempty patches.
Each center lies on the original outer boundary at radius `K R`.
The transverse coordinates run from `-K R` to `K R` in steps of `2 R`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {K R : ℕ}

/-- Round a single coordinate to the nearest grid point, including both
endpoints of the interval. -/
private theorem round (hR : 1 ≤ R) {x : ℤ}
    (hx : -((K * R : ℕ) : ℤ) ≤ x ∧ x ≤ (K * R : ℕ)) :
    ∃ a : Fin (K + 1), -(R : ℤ) ≤ x - coordinate K R a ∧ x - coordinate K R a ≤ R := by
  let y := (x + ((K * R : ℕ) : ℤ) + R).toNat
  have hy : (y : ℤ) = x + ((K * R : ℕ) : ℤ) + R := by
    unfold y
    omega
  have hp : 0 < 2 * R := by omega
  have hk : y / (2 * R) < K + 1 := by
    apply (Nat.div_lt_iff_lt_mul hp).mpr
    rw [show (K + 1) * (2 * R) = 2 * (K * R) + 2 * R by ring]
    omega
  refine ⟨⟨_, hk⟩, ?_⟩
  have hl := Nat.div_mul_le_self y (2 * R)
  have hu := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (y / (2 * R)))
  rw [Nat.succ_mul] at hu
  simp only [coordinate]
  omega

theorem center_mem (K R : ℕ) (j : Index K) : center K R j ∈ box (K * R) := by
  rw [box_mem_iff, Fin.forall_iff_succAbove j.1.1]
  simp only [center, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · split <;> omega
  · intro i
    have h := Nat.mul_le_mul_right (2 * R) (Nat.le_of_lt_succ (j.2 i).isLt)
    rw [show K * (2 * R) = 2 * (K * R) by ring] at h
    unfold coordinate
    omega

/-- The center itself belongs to its patch, even on the edges and
corners where several different signed normals cover the same point. -/
theorem center_mem_part (hK : 32 ≤ K) (hR : 1 ≤ R) (j : Index K) :
    (⟨center K R j, center_mem K R j⟩ : ↥(box (K * R))) ∈ part K R j := by
  refine Finset.mem_filter.mpr ⟨mem_outer.mpr ?_, ?_⟩
  · intro hx
    have hn := (box_mem_iff _ _).mp hx j.1.1
    have he := center_normal K R j
    have hm := Nat.mul_le_mul_right R (Nat.sub_le K 1)
    have hp := Nat.mul_pos (show 0 < K by omega) hR
    dsimp only at hn
    omega
  · change center K R j - center K R j ∈ box R
    rw [sub_self, Critical.mem_box_norm, norm_zero]
    exact Nat.cast_nonneg _

theorem nonempty (hK : 32 ≤ K) (hR : 1 ≤ R) (j : Index K) : (part K R j).Nonempty :=
  ⟨_, center_mem_part hK hR j⟩

/-- The normal coordinate of a point in the enlarged layer is within
`R` of one of the two outer faces. Round the other two independently. -/
theorem cover (hK : 32 ≤ K) (hR : 1 ≤ R) {x : ↥(box (K * R))}
    (hx : x ∈ outer K R) : ∃ j : Index K, x ∈ part K R j := by
  have hbox := (box_mem_iff _ _).mp x.property
  obtain ⟨i, hi⟩ := not_forall.mp (mt (box_mem_iff _ _).mpr (mem_outer.mp hx))
  have hspan : (K - 1) * R + R = K * R := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ K)]
  have hpos := Nat.mul_pos (show 0 < K - 1 by omega) hR
  have hn : ∃ b : Bool,
      let c := if b then ((K * R : ℕ) : ℤ) else -((K * R : ℕ) : ℤ)
      (-(R : ℤ) ≤ x.val i - c ∧ x.val i - c ≤ R) := by
    have h := hbox i
    by_cases hp : 0 ≤ x.val i
    · refine ⟨true, ?_⟩
      simp only [ite_true]
      omega
    · refine ⟨false, ?_⟩
      simp only [Bool.false_eq_true, ite_false]
      omega
  obtain ⟨b, hb⟩ := hn
  choose a ha using fun k : Fin 2 => round hR (hbox (i.succAbove k))
  refine ⟨((i, b), a), Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
  rw [box_mem_iff, Fin.forall_iff_succAbove i]
  simp only [Pi.sub_apply, center, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  exact ⟨hb, ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Face
