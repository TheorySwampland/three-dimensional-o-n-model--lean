module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Separate.Area
import Mathlib.Tactic.Linarith

/-! # Reading a collar around a finite set

Only the tested set needs a buffer inside the cube. We charge the
positive-time sheet with its own sites on the small side. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate

open StatisticalMechanics UniqueCFT.Entropy
open Plane (layer place sample record)
open Arm.Opening.Guard (flat_mem depth_attained mem_shell rise shell)
open Prior (flat)
open Prior.Square (Blocked)

variable {n k : ℕ} {l C K : ℝ} {a : Site} {Z A : Finset Sweep.Site}

/-- The cost of the roof, including the room for the blocks that meet it. -/
theorem room_shell (ne : A.Nonempty) (hl : 1 ≤ l)
    (hb : ∀ i ∈ A, ‖place i‖ + 34*l ≤ n ∧ ‖place i - a‖ + 18*l ≤ k*l) :
    Room n k l a (shell n A (16*l)) := by
  intro x hx
  obtain ⟨_, h₀, h⟩ := mem_shell.mp hx
  obtain ⟨i, hi, he⟩ := depth_attained (p := x 1) (q := x 2) ne
  have h₁ := (abs_le.mp h).2
  rw [rise, he] at h₁
  have ht : (1:ℝ) ≤ x 0 := by exact_mod_cast h₀
  have h₂ := abs_nonneg ((x 1 : ℝ) - i 0)
  have h₃ := abs_nonneg ((x 2 : ℝ) - i 1)
  have hd : ‖x - place i‖ ≤ 18*l := by
    have hr : 0 ≤ 18*l := by linarith only [hl]
    refine (pi_norm_le_iff_of_nonneg hr).mpr fun j => ?_
    rw [Pi.sub_apply, Int.norm_eq_abs, Int.cast_sub]
    fin_cases j
    · change |(x 0 : ℝ) - ((0 : ℤ) : ℝ)| ≤ _
      rw [Int.cast_zero, sub_zero]
      rw [abs_of_nonneg (by linarith only [ht])]
      linarith only [h₁, h₂, h₃, hl]
    · change |(x 1 : ℝ) - i 0| ≤ _
      linarith only [h₁, h₃, ht, hl]
    · change |(x 2 : ℝ) - i 1| ≤ _
      linarith only [h₁, h₂, ht, hl]
  obtain ⟨hw, hd'⟩ := hb i hi
  have htri := norm_sub_norm_le (x - a) (place i - a)
  rw [sub_sub_sub_cancel_right] at htri
  exact ⟨by linarith only [hw, hd, norm_sub_norm_le x (place i)],
    by linarith only [hd', hd, htri]⟩

theorem collar (ha₀ : a 0 = 0) (hb : Blocked n C) (hc : 0 ≤ C) (hl : 1 ≤ l)
    (hz : Z ⊆ layer n) (ha : A ⊆ layer n \ Z) (ne : A.Nonempty)
    (hA : ∀ i ∈ A, ‖place i‖ + 34*l ≤ n ∧ ‖place i - a‖ + 18*l ≤ k*l)
    (hgap : ∀ i ∈ layer n, ∀ j ∈ A, |(i 0 : ℝ) - j 0| + |(i 1 : ℝ) - j 1| ≤ 32*l →
      i ∈ Z ∪ A)
    (hK : 0 ≤ K)
    (hamp : ∀ Z A B : Finset Sweep.Site, ∀ T, Prior.Cut n Z A B T →
      record n Z A ≤ K * (1 + Prior.cmi (sample n) (flat Z) (flat A) (flat B) +
        Prior.cmi (sample n) (flat Z) (flat A ∪ flat B) T)) :
    record n Z A ≤ K * (1 + (columns k).card * C + (columns k).card * C) := by
  let B := layer n \ (Z ∪ A)
  have cut := Arm.Opening.Guard.roof hz ha (show 2 ≤ 16*l by linarith only [hl])
    (fun i hi j hj h => hgap i hi j hj (by linarith only [h]))
  have hfar : ∀ i ∈ B, ∀ j ∈ A, 32*l ≤ |(i 0 : ℝ) - j 0| + |(i 1 : ℝ) - j 1| := by
    intro i hi j hj
    obtain ⟨h, h'⟩ := Finset.mem_sdiff.mp hi
    exact le_of_not_ge fun h₀ => h' (hgap i h j hj h₀)
  have hr : Room n k l a (flat A) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := flat_mem.mp hx
    obtain ⟨h₁, h₂⟩ := hA i hi
    exact ⟨by linarith only [h₁, hl], by linarith only [h₂, hl]⟩
  have ha' := ha.trans Finset.sdiff_subset
  have hb' : B ⊆ layer n := Finset.sdiff_subset
  have h₁ := planar ha₀ hb hc hl hz ha' hb' cut.left.symm cut.right.symm hr hfar
  have h₂ := upper ha₀ ne hb hc hl hz ha' hb' cut.left.symm cut.right.symm (room_shell ne hl hA) hfar
  refine (hamp _ _ _ _ cut).trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact add_le_add (add_le_add le_rfl h₁) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Separate
end
