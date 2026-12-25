module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Plateau
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Volume

/-! The tiles of the plateau in plateau/spread.md, (1). They replace the Fourier series of
that page: a mean over translations of a window times the plateau is a sum over the tiles of
bounded windows times one tile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Duration (Window)
open Fourth (cube cube_apply cube_nonneg)
open Ratio.Trace (slide slide_apply slide_support mem_box)

variable {w P f : Window} {l r a b : ℕ} {A s : ℝ} {c x : Site}

theorem le_cube (hf : f.support ⊆ box r) (hA : ∀ x, |f x| ≤ A) (x : Site) :
    |f x| ≤ A * cube r x := by
  rw [cube_apply]
  split_ifs with hx
  · rw [mul_one]
    exact hA x
  · rw [Finsupp.notMem_support_iff.mp fun h => hx (hf h), abs_zero, mul_zero]

theorem cube_support (r : ℕ) : (cube r).support ⊆ box r := fun x hx => by
  by_contra h
  exact Finsupp.mem_support_iff.mp hx (by rw [cube_apply, ite_eq_right h])

theorem abs_cube_le (r : ℕ) (x : Site) : |cube r x| ≤ 1 := by
  rw [cube_apply]
  split_ifs <;> simp

theorem tile_eq (r : ℕ) (c : Site) : tile r c = slide c (cube r) := rfl

theorem abs_tile_le (r : ℕ) (c x : Site) : |tile r c x| ≤ 1 := by
  rw [tile_eq, slide_apply]
  exact abs_cube_le r _

theorem tile_support (hc : c ∈ box a) : (tile r c).support ⊆ box (r + a) :=
  slide_support (cube_support r) hc

theorem slide_tile (r : ℕ) (a c : Site) : slide a (tile r c) = tile r (c + a) := by
  ext x
  rw [slide_apply, tile_eq, tile_eq, slide_apply, slide_apply, sub_sub, add_comm c]

theorem sum_shift_le (S : Finset Site) (P : Window) (x : Site) :
    ∑ a ∈ S, |P (x - a)| ≤ mass P := by
  classical
  have h1 : ∑ a ∈ S, |P (x - a)| = ∑ y ∈ S.image (x - ·), |P y| :=
    (Finset.sum_image (f := fun y => |P y|) (g := fun a => x - a)
      fun a _ b _ h => sub_right_injective h).symm
  rw [h1, mass_eq_sum (Finset.subset_union_right (s₁ := S.image (x - ·)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => abs_nonneg _

/-- The part of the mean of a window that meets a tile. -/
def share (w P : Window) (l : ℕ) (c : Site) : Window :=
  ∑ a ∈ w.support, (if c - a ∈ shelf l then w a else 0) • slide a P

theorem share_support (hw : w.support ⊆ box r) (hP : P.support ⊆ box b) :
    (share w P l c).support ⊆ box (b + r) := by
  classical
  refine Finsupp.support_finsetSum.trans (Finset.biUnion_subset.mpr fun x hx => ?_)
  exact Finsupp.support_smul.trans (slide_support hP (hw hx))

theorem abs_share_le (hs : ∀ x, |w x| ≤ s) (P : Window) (l : ℕ) (c x : Site) :
    |share w P l c x| ≤ s * mass P := by
  have h0 : 0 ≤ s := (abs_nonneg _).trans (hs 0)
  rw [share, Finsupp.finsetSum_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_shift_le w.support P x) h0)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [Finsupp.smul_apply, smul_eq_mul, slide_apply, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  split_ifs
  · exact hs a
  · rwa [abs_zero]

theorem slide_plateau (a : Site) (l : ℕ) : slide a (plateau l) =
    ((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ • ∑ c ∈ shelf l, tile (2 ^ (l - 8)) (c + a) := by
  ext x
  rw [slide_apply, plateau, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply,
    Finsupp.finsetSum_apply]
  simp only [← slide_tile, slide_apply]

/-- The mean over translations as a sum over tiles. -/
theorem resum (hw : w.support ⊆ box r) (B : Window →ₗ[ℝ] Window →ₗ[ℝ] ℝ) (P : Window) (l : ℕ) :
    ∑ a ∈ w.support, w a * B (slide a P) (slide a (plateau l)) =
      ((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ *
        ∑ c ∈ box (2 ^ (l + 3) + r), B (share w P l c) (tile (2 ^ (l - 8)) c) := by
  classical
  have h1 (a : Site) (ha : a ∈ w.support) (F : Site → ℝ) : ∑ c ∈ shelf l, F (c + a) =
      ∑ c ∈ box (2 ^ (l + 3) + r), if c - a ∈ shelf l then F c else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij' (· + a) (· - a) (fun c hc => ?_) (fun c hc => ?_) (by simp) (by simp)
      (by simp)
    · refine Finset.mem_filter.mpr ⟨mem_box.mpr fun k => ?_, by simpa using hc⟩
      have h2 := mem_box.mp (Finset.mem_filter.mp hc).1 k
      have h3 := mem_box.mp (hw ha) k
      rw [Pi.add_apply]
      push_cast at h2 ⊢
      omega
    · exact (Finset.mem_filter.mp hc).2
  have h2 (a : Site) (ha : a ∈ w.support) : w a * B (slide a P) (slide a (plateau l)) =
      ((2 * 2 ^ (l - 8) + 1 : ℝ) ^ 3)⁻¹ * ∑ c ∈ box (2 ^ (l + 3) + r),
        (if c - a ∈ shelf l then w a else 0) * B (slide a P) (tile (2 ^ (l - 8)) c) := by
    rw [slide_plateau, map_smul, map_sum, smul_eq_mul, mul_left_comm,
      h1 a ha fun c => B (slide a P) (tile (2 ^ (l - 8)) c), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [share, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
