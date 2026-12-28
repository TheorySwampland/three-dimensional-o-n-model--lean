module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Limit

/-! Patches of a fixed end. The side walls stay free. Each patch of
the first end fits in an inner box with the whole opposite end outside
its fourfold enlargement. This bounds the cost of changing the two end
fields from orthogonal to parallel on the shorter cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open StatisticalMechanics NonGaussian Threshold
open PhaseDiagram.Pressure (box_mem_iff)
open Stress.Fixed.Construction.WallGate

namespace Patch

abbrev Index := Fin 96 × Fin 96

def center (R : ℕ) (p : Index) : Site :=
  ![0, ((p.1.val * (R / 8) : ℕ) : ℤ) - 4 * R, ((p.2.val * (R / 8) : ℕ) : ℤ) - 4 * R]

/-- The time origin is on the first variable slice. -/
def slab (R n : ℕ) : Finset Site := Prism.column 0 (base R) 0 n

def slice (D : Finset Site) (z : ℤ) : Finset Site := D.filter fun x => x 0 = z

variable {R n : ℕ}

theorem coordinate (hR : 16 ≤ R) {z : ℤ} (hz : -(4 * R : ℤ) ≤ z ∧ z ≤ 4 * R) :
    ∃ i : Fin 96, 0 ≤ z - (((i.val * (R / 8) : ℕ) : ℤ) - 4 * R) ∧
      z - (((i.val * (R / 8) : ℕ) : ℤ) - 4 * R) ≤ R / 8 := by
  let r := R / 8
  let a := (z + 4 * R).toNat
  have hr : 1 ≤ r := by unfold r; omega
  have ha : a < 96 * r := by unfold a r; omega
  refine ⟨⟨a / r, (Nat.div_lt_iff_lt_mul hr).mpr ha⟩, ?_⟩
  have h₁ := Nat.div_mul_le_self a r
  have h₂ := Nat.lt_mul_div_succ a hr
  rw [mul_add, mul_one, mul_comm r] at h₂
  change 0 ≤ z - (((a / r * r : ℕ) : ℤ) - 4 * R) ∧
    z - (((a / r * r : ℕ) : ℤ) - 4 * R) ≤ _
  have he : (r : ℤ) = (R : ℤ) / 8 := by unfold r; omega
  have ha' : (a : ℤ) = z + 4 * R := by unfold a; omega
  omega

theorem cover (hR : 16 ≤ R) {x : Site} (hx : x ∈ slice (slab R n) 0) :
    ∃ p : Index, x - center R p ∈ box (R / 8) := by
  obtain ⟨hm, h₀⟩ := Finset.mem_filter.mp hx
  have hb := ((Prism.mem_column_iff (Prism.face_flat 0 (4 * R))).mp hm).2.2
  rw [h₀, Pi.single_zero, sub_zero] at hb
  have hc := (box_mem_iff _ _).mp (Finset.mem_filter.mp hb).1
  obtain ⟨i, hi⟩ := coordinate hR (z := x 1) (by have := hc 1; omega)
  obtain ⟨j, hj⟩ := coordinate hR (z := x 2) (by have := hc 2; omega)
  refine ⟨(i, j), (box_mem_iff _ _).mpr fun d => ?_⟩
  fin_cases d <;> simp [center] at * <;> omega

theorem far (hn : 4 * (R / 8) < n) (p : Index) (x : Site)
    (hx : x ∈ slice (slab R n) n) : x - center R p ∉ box (4 * (R / 8)) := by
  intro hm
  have hv := (box_mem_iff _ _).mp hm 0
  have ht := (Finset.mem_filter.mp hx).2
  simp [center] at hv
  omega

theorem uniform (hR : 16 ≤ R) (hn : 4 * (R / 8) < n) :
    Angle.UniformCross (slab R n) (slice (slab R n) 0) (slice (slab R n) n)
      (55296 * standardCurvature (R / 8)) := by
  let D := slab R n
  let S := slice D 0
  let T := slice D n
  let U (p : Index) := S ∩ Angle.cube (center R p) (R / 8)
  have hc (x) (hx : x ∈ S) : ∃ p, x ∈ U p := by
    obtain ⟨p, hp⟩ := cover hR hx
    exact ⟨p, Finset.mem_inter.mpr ⟨hx, Angle.mem_cube.mpr hp⟩⟩
  have hu (p : Index) : Angle.UniformCross D T (U p) (6 * standardCurvature (R / 8)) :=
    Angle.uniformCross_swap (annulus (R / 8) (by omega) (center R p) D (U p) T
      (fun _ hx => Angle.mem_cube.mp (Finset.mem_inter.mp hx).2) (far hn p))
  have he := Angle.uniformCross_swap
    (Angle.uniformCross_cover U (fun _ => Finset.inter_subset_left) hc hu)
  norm_num [Index, ← mul_assoc] at he
  exact he

theorem short_cross (hR : 16 ≤ R) (hn : 4 * (R / 8) < n) :
    cross (slab R n) (face _ 0) (face _ n) ≤ 55296 * standardCurvature (R / 8) := by
  refine latticeCross_of_uniform (uniform hR hn) ?_ betaChi_pos.le le_rfl
    (face_nonneg 0) (face_nonneg n) ?_ ?_
  · intro x hx hy
    have h₁ := (Finset.mem_filter.mp hx).2
    have h₂ := (Finset.mem_filter.mp hy).2
    omega
  · exact fun x hx => ite_eq_right (fun he => hx (Finset.mem_filter.mpr ⟨x.property, he⟩))
  · exact fun x hx => ite_eq_right (fun he => hx (Finset.mem_filter.mpr ⟨x.property, he⟩))

/-- The right end either agrees with the left one or points along
the orthogonal spin coordinate. -/
def joint (R n : ℕ) (i : Fin (2 : ℕ+)) : ℝ :=
  let G := graph (slab R n)
  Angle.jointZ G.left G.right G.coupling (face _ 0) (face _ n) i

theorem joint_pos (R n : ℕ) (i : Fin (2 : ℕ+)) : 0 < joint R n i :=
  Angle.jointZ_pos _ _ _ _ _ _

theorem joint_le (hR : 16 ≤ R) (hn : 4 * (R / 8) < n) :
    joint R n 0 ≤ Real.exp (110592 * standardCurvature (R / 8)) * joint R n 1 := by
  let G := graph (slab R n)
  have h := Angle.jointZ_le (u := G.left) (v := G.right) G.nonneg (face_nonneg 0) (face_nonneg n)
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (joint_pos _ _ _).le)
  change 2 * cross (slab R n) (face _ 0) (face _ n) ≤ _
  linarith only [short_cross hR hn]

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
