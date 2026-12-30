module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Flight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Stable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The word of the fine letters of a cell as one letter. The logarithmic
integral of the words on a set of cells is the one of the fine letters
on all children. A corner combination of words is the sum of the corner
combinations of the children of the first cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (child child_mem offset grouped combine)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region width)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- The corners of a rectangle. -/
def spot (l r : Site) (h : Fin 3 → Bool) : Site := fun i => if h i then r i else l i

theorem corner_grid (g : Site → ℝ) (a b : Site) (hab : ∀ j, a j ≤ b j+1) :
    ∑ u ∈ cells a b, corners g u = ∑ h, sign h*g (spot a (fun j => b j+1) h) := by
  let β (l r : Site) : ℝ := ∑ h, sign h*g (spot l r h)
  have hs (l r : Site) (j : Fin 3) (t : ℤ) : β l r = β l (update r j t) + β (update l j t) r := by
    have hp (G : (Fin 3 → Bool) → ℝ) : ∑ h, sign h*G h = 1/2*∑ h, sign h*(G h - G (flip j h)) := by
      simpa only [smul_eq_mul] using pair_sum j G
    simp only [β]
    rw [hp fun h => g (spot l r h),hp fun h => g (spot l (update r j t) h),hp fun h => g (spot (update l j t) r h),
      ← mul_add,← sum_add_distrib]
    refine congrArg (1/2*·) (sum_congr rfl fun h _ => ?_)
    have h₁ (h : Fin 3 → Bool) (hj : h j = true) : spot (update l j t) r h = spot l r h := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [spot,hj]
      · simp [spot,update_of_ne hi]
    have h₂ (h : Fin 3 → Bool) (hj : h j = false) : spot l (update r j t) h = spot l r h := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [spot,hj]
      · simp [spot,update_of_ne hi]
    have h₃ (h : Fin 3 → Bool) (hj : h j = true) : spot l (update r j t) h = spot (update l j t) r (flip j h) := by
      funext i
      by_cases hi : i = j
      · subst hi; simp [spot,flip,hj]
      · simp [spot,flip,update_of_ne hi]
    have h₄ : flip j h j = !h j := update_self ..
    cases hj : h j
    · rw [hj] at h₄
      have h₅ := h₃ (flip j h) h₄
      rw [flip_flip] at h₅
      rw [h₂ h hj,h₁ (flip j h) h₄,h₅]
      ring
    · rw [hj] at h₄
      rw [h₁ h hj,h₂ (flip j h) h₄,h₃ h hj]
      ring
  refine Eq.trans (sum_congr rfl fun u _ => sum_congr rfl fun h _ => ?_) (grid_sum hs a b hab)
  refine congrArg (sign h*g ·) (funext fun i => ?_)
  simp only [spot,step,Pi.add_apply]
  split_ifs <;> simp

variable {A : Type} {m L : ℕ}

/-- The fine letters of a family of words. -/
def join (z : Site → Word A m) (j : Site) : A := z (Block.index 0 m j) (offset m j)

theorem join_child (z : Site → Word A m) (i : Site) (d : ↥(box m)) : join z (child m i d) = z i d := by
  have h : Block.index 0 m (child m i d) = i := Block.mem_tile.mp (child_mem m i d)
  have h₁ : offset m (child m i d) = d := Subtype.ext (by
    change child m i d - width m • Block.index 0 m (child m i d) = d.val
    rw [h,child,add_sub_cancel_left])
  rw [join,h,h₁]

theorem child_offset (j : Site) : child m (Block.index 0 m j) (offset m j) = j := add_sub_cancel _ _

private theorem index_apply (r : ℕ) (x : Site) (j : Fin 3) : Block.index 0 r x j = (x j+r)/(2*r+1) := by
  simp [Block.index,Block.width]

theorem index_group (x : Site) : Block.index 0 (combine m L) x = Block.index 0 m (Block.index 0 L x) := by
  funext j
  rw [index_apply,index_apply,index_apply]
  have h₁ : (0:ℤ) ≤ 2*L+1 := by positivity
  have h₂ : (2*(L:ℤ)+1) ≠ 0 := by positivity
  rw [← Int.add_mul_ediv_right _ _ h₂,Int.ediv_ediv_of_nonneg h₁]
  congr 1
  · simp only [combine,Block.width]
    push_cast
    ring
  · simp only [combine,Block.width]
    push_cast
    ring

theorem region_group (T : Finset Site) : region 0 (combine m L) T = region 0 L (region 0 m T) := by
  ext x
  rw [Block.mem_region,Block.mem_region,Block.mem_region,index_group]

theorem region_cells (a b : Site) : region 0 m (cells a b) =
    cells (fun j => (2*m+1)*a j - m) fun j => (2*m+1)*b j + m := by
  ext x
  rw [Block.mem_region,mem_cells,mem_cells]
  refine forall_congr' fun j => ?_
  have h : (0:ℤ) < 2*m+1 := by positivity
  have h₀ : (x j+(m:ℤ))/(2*m+1) ≤ b j ↔ x j+m < (b j+1)*(2*m+1) := by
    rw [← Int.lt_add_one_iff,Int.ediv_lt_iff_lt_mul h]
  rw [index_apply,Int.le_ediv_iff_mul_le h,h₀]
  constructor
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    constructor <;> linarith

variable [Fintype A] {P : Sensor A 0 L}

theorem load_group (P : Sensor A 0 L) (z : Site → Word A m) (T : Finset Site) (σ : Ω) :
    load (grouped P m) z T σ = load P (join z) (region 0 m T) σ := by
  have h : chance (grouped P m) z T = chance P (join z) (region 0 m T) := funext fun τ => by
    rw [chance,chance,← prod_fiberwise_of_maps_to (g := Block.index 0 m) (t := T) fun j hj => Block.mem_region.mp hj]
    refine prod_congr rfl fun i hi => ?_
    change ∏ d, (P.read τ (child m i d)).mass (z i d) = _
    refine prod_nbij (child m i) (fun d _ => ?_) (fun d _ d' _ hd => ?_) (fun j hj => ?_) fun d _ => by rw [join_child]
    · have hd : Block.index 0 m (child m i d) = i := Block.mem_tile.mp (child_mem m i d)
      exact mem_filter.mpr ⟨Block.mem_region.mpr (by rw [hd]; exact hi),hd⟩
    · exact Subtype.ext (add_left_cancel hd)
    · have hj' := (mem_filter.mp (mem_coe.mp hj)).2
      exact ⟨offset m j,mem_coe.mpr (mem_univ _),by rw [← hj',child_offset]⟩
  rw [load,load,h,region_group]

/-- The corner combination of the words. -/
theorem corner_group (P : Sensor A 0 L) (R : ℕ) (z : Site → Word A m) (σ : Ω) : corner (grouped P m) R z σ =
    ∑ u ∈ box m, cut P (join z) u (fun _ => (2*m+1)*(R:ℤ)+m) σ := by
  have h₁ := corner_grid (fun u => load P (join z) (cells u fun _ => (2*m+1)*(R:ℤ)+m) σ) (fun _ => -(m:ℤ))
    (fun _ => (m:ℤ)) fun _ => by omega
  refine Eq.trans ?_ h₁.symm
  rw [corner,cut,corners]
  refine sum_congr rfl fun h _ => congrArg (sign h * ·) ?_
  rw [load_group,region_cells]
  refine congrArg (fun a => load P (join z) (cells a _) σ) (funext fun j => ?_)
  simp only [spot,step,zero_add]
  split_ifs <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
