module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross.Definition
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
import Mathlib.Tactic

/-! Each exterior neighbor belongs to exactly one component. Grouping the
absolute axial coordinates by component therefore preserves the bound
of six bond strengths at a single site. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross

open ExternalField (axial)
open Directional (mem_adjacent card_adjacent)
open PhaseDiagram.Decay.Radial (rad mem_box_iff rad_add_step_le rad_sub_step_le)

variable {N : ℕ+} {Λ : Finset Site} {β : ℝ} {a j : Fin N} {r : ℕ} {z x y : Site}

theorem outside (hy : y ∈ neighbors Λ z r x) : y ∈ Λ ∧ y ∉ Cut.cube z r :=
  Finset.mem_sdiff.mp (Finset.mem_inter.mp hy).2

theorem inner (Λ : Finset Site) (z : Site) (hx : rad x < r) : neighbors Λ z r x = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨i,rfl | rfl⟩ := mem_adjacent.mp (Finset.mem_inter.mp hy).1
  · exact (outside hy).2 (Finset.mem_image.mpr
      ⟨_,mem_box_iff.mpr ((rad_add_step_le x i).trans hx),(add_assoc _ _ _).symm⟩)
  exact (outside hy).2 (Finset.mem_image.mpr
    ⟨_,mem_box_iff.mpr ((rad_sub_step_le x i).trans hx),(add_sub_assoc _ _ _).symm⟩)

theorem neighbor_bound (hβ : 0 ≤ β) (a : Fin N) (z : Site) (r : ℕ) (σ : Pattern N Λ) (x : Site) :
    β * (∑ y ∈ neighbors Λ z r x, |Flag.axis a σ y|) ≤ 6 * β := by
  rw [mul_comm (6 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum
    (g := fun _ => (1:ℝ)) fun y hy => ?_).trans ?_) hβ
  · rw [Flag.axis_of_mem a σ (outside hy).1]
    exact ExternalField.Decay.abs_coord_le _ _ _
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have hc : (neighbors Λ z r x).card ≤ 6 :=
    (Finset.card_le_card Finset.inter_subset_left).trans (card_adjacent (z+x))
  exact_mod_cast hc

theorem data (hβ : 0 ≤ β) (haj : a ≠ j) (h : ℝ) (z : Site) (r : ℕ)
    (rep : ↥Λ → ↥Λ) (σ : Pattern N Λ) :
    Wire.Data β a j h r (profile β a j h z r σ) (coupling β a z r rep σ) := by
  constructor
  · intro x
    simp [profile, Cut.strip]
  · intro x _ i
    by_cases hi : i = a
    · subst i
      simpa [profile, Cut.strip, axial, haj] using (by positivity : (0:ℝ) ≤ 6*β)
    simp only [profile, Cut.strip, ite_eq_right hi, full, add_sub_cancel_left, abs_mul,
      abs_of_nonneg hβ]
    exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hβ).trans
      (neighbor_bound hβ i z r σ x)
  · intro x _ hx
    funext i
    by_cases hi : i = a
    · subst i
      simp [profile, Cut.strip, axial, haj]
    simp [profile, Cut.strip, full, hi, inner Λ z hx]
  · intro k x
    refine mul_nonneg hβ (Finset.sum_nonneg fun y _ => ?_)
    unfold part
    split_ifs <;> positivity
  · intro x
    simp only [coupling, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq (congrArg (β * ·) (Finset.sum_congr rfl fun y hy => ?_)))
      (neighbor_bound hβ a z r σ x.val)
    simp [part, (outside hy).1]
  · intro k x hx
    simp [coupling, inner Λ z hx]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cross
