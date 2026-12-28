module

public import ONModel3D.StatisticalMechanics.Cylinder.Cuts.Definition
import Mathlib.Tactic

/-! Separation of the two sets and thickness of the random strip. A
witness at one exterior point removes the entire neighbouring disk after one shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts

open MeasureTheory High Displacement
open Stiffness.Cut.Random

variable {L b d : ℕ+} {r a z X : ℝ}
  {A B : Finset (Torus L b d)} {i j : Torus L b d}
  {ξ : Torus L b d → ℝ} {W : Finset (Torus L b d) → ℝ}

theorem apart_cut (hAB : apart a A B) (hz : z ∈ Set.Ioc (a/4) (a/2))
    (hscale : r ^ 2 ≤ a / 8) (hξ : ∀ i, |ξ i| ≤ r ^ 2) :
    apart (a/8) A (cut A z ξ) ∧ apart (a/8) B (cut A z ξ)ᶜ := by
  constructor
  · intro u hu x hx
    have hy := mem_cut.mp hx u hu x
    rw [gap_self] at hy
    change _ ≤ gap u x
    linarith only [hy, hscale, hz.1, (abs_le.mp (hξ x)).2]
  · intro v hv x hx
    obtain ⟨u, hu, j, hj⟩ := notMem_cut.mp (Finset.mem_compl.mp hx)
    have hab : a ≤ gap u v := hAB u hu v hv
    change _ ≤ gap v x
    rw [gap_comm]
    linarith only [hab, gap_triangle u x v, hj, gap_nonneg j x, (abs_le.mp (hξ j)).1, hz.2,
      hscale, sq_nonneg r]

theorem strip_bounds (hr : 1 ≤ r) (hξ : ∀ i, |ξ i| ≤ r ^ 2)
    (hi : i ∈ strip r (cut A z ξ)) :
    (∀ u ∈ A, z - 3 * r ^ 2 ≤ gap u i) ∧
    ∃ u ∈ A, ∃ x j, gap i x ≤ r + 1 ∧ gap u x + gap j x + ξ j < z := by
  obtain ⟨⟨y, hy, hyi⟩, x, hx, hxi⟩ := (Finset.mem_filter.mp hi).2
  obtain ⟨u, hu, j, hj⟩ := notMem_cut.mp (Finset.mem_compl.mp hx)
  refine ⟨fun v hv => ?_, u, hu, x, j, mem_disk.mp hxi, hj⟩
  have h := mem_cut.mp hy v hv y
  rw [gap_self] at h
  have hr' : r + 1 ≤ 2 * r ^ 2 := by nlinarith only [hr, sq_nonneg (r - 1)]
  linarith only [gap_triangle v i y, (abs_le.mp (hξ y)).2, h, hr', mem_disk.mp hyi]

theorem strip_subset (hr : 1 ≤ r) (hξ : ∀ i, |ξ i| ≤ r ^ 2) :
    strip r (cut A z ξ) ⊆ cut A (z - 3 * r ^ 2) 0 \ cut A (z + 3 * r ^ 2) 0 := by
  intro i hi
  obtain ⟨ha, u, hu, x, j, hx, hj⟩ := strip_bounds hr hξ hi
  refine Finset.mem_sdiff.mpr ⟨mem_plain.mpr ha, fun he => ?_⟩
  have hr' : r + 1 ≤ 2 * r ^ 2 := by nlinarith only [hr, sq_nonneg (r - 1)]
  rw [gap_comm] at hx
  linarith only [mem_plain.mp he u hu, gap_triangle u x i, hx, hj, (abs_le.mp (hξ j)).1,
    gap_nonneg j x, hr']

theorem remove_disk (hr : 1 ≤ r) (hξ : ∀ i, |ξ i| ≤ r ^ 2)
    (hi : i ∈ strip r (cut A z ξ)) :
    ∃ j, i ∈ disk (8 * r ^ 2) j ∧
      cut A z (ξ - Pi.single j (8 * r)) ⊆ cut A z ξ \ disk r i := by
  obtain ⟨ha, u, hu, x, j, hx, hj⟩ := strip_bounds hr hξ hi
  rw [gap_comm] at hx
  refine ⟨j, mem_disk.mpr ?_, fun y hy => Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
  · have hr' : r + 1 ≤ 2 * r ^ 2 := by nlinarith only [hr, sq_nonneg (r - 1)]
    linarith only [ha u hu, gap_triangle u x i, gap_triangle j x i, hx, hj,
      (abs_le.mp (hξ j)).1, hr']
  · exact cut_mono (sub_le_self _ (single_nonneg j (by linarith only [hr]))) hy
  · intro h
    have hh := mem_cut.mp hy u hu j
    rw [Pi.sub_apply, Pi.single_eq_same] at hh
    linarith only [gap_triangle u x y, gap_triangle j x y, gap_triangle x i y,
      mem_disk.mp h, hx, hj, hh, hr]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Cuts
end
