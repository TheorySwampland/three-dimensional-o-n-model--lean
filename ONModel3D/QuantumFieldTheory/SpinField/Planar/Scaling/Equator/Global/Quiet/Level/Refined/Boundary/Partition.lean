module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The same boundary net works for two lifted coordinate systems
on a common refinement. Only the diameter of the coarser tiles
enters in locating their strip windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary

open Set Metric
open Refined.Valuation

variable {ι : Type*} [DecidableEq ι]
    {p q : Grid ι} {a : Strips ι} {i j : ι} {S T U E A B X : Finset ι}
    {f g : Finset ι → ℝ} {d k l : ℕ}

open Refined.Refinement (lift)
open Refined.Cell (grid strip anchor Fine)

variable {z : ι → ℂ} {s t : ℝ} {u v : ℂ} {D : ι → Set ℂ} {F : Set ℂ}

open Refined.Refinement (Extends live mem_live forget)
open Refined.Cell (tile sheets strip_bounds anchor_mem envelope anchor_bound index Resolves)
open Refined.Valuation (Grid)
variable [Fintype ι] {κ : Type*} [DecidableEq κ] [Fintype κ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}
    {G : κ → Set ℂ} {j : ι → κ} {a : ℝ}

theorem position (h : Extends M (envelope a) D G j) (ha : a ∈ Ioo (1:ℝ) 2)
    (hs : 0 < s) (hf : Fine (tile (envelope a) D) (s/8)) :
    Position (lift (sheets a s D) (forget j)) (anchor (tile (envelope a) G))
      (live (envelope a) G) s := by
  let A := tile (envelope a) D
  let B := tile (envelope a) G
  have hh (i : Finset κ) (hi : i ∈ live (envelope a) G) :
      dist (anchor B i) (anchor A (forget j i)) ≤ s/8 := by
    have he := h.subset i (anchor_mem (mem_live.mp hi))
    exact hf _ _ he _ (anchor_mem ⟨_,he⟩)
  have hl (c : ℂ) : Located (Refinement.up (strip A c s) (forget j)) (anchor B)
      (live (envelope a) G) s c := by
    intro i hi
    change |dist (anchor B i) c - ((strip A c s).label (forget j i):ℝ)*s| ≤ _
    obtain ⟨h₁,h₂⟩ := strip_bounds A c hs (forget j i)
    have h₃ := abs_le.mp (abs_dist_sub_le (anchor B i) (anchor A (forget j i)) c)
    exact abs_le.mpr ⟨by linarith only [h₁,h₃,hh _ hi,hs],by linarith only [h₂,h₃,hh _ hi,hs]⟩
  refine ⟨hs,hl _,hl _,hl _,?_⟩
  intro i hi k hk he
  have hd : dist (anchor A (forget j i)) (anchor A (forget j k)) ≤ 16*s :=
    le_of_not_gt fun hm => he (Cell.grid_separates hs (anchor_bound ha D _) (anchor_bound ha D _) hm)
  linarith only [hs,hh _ hi,hh _ hk,hd,dist_triangle (anchor B i) (anchor A (forget j i)) (anchor B k),
    dist_triangle_right (anchor A (forget j i)) (anchor B k) (anchor A (forget j k))]

variable {r : ℝ}

theorem pair_control (hp : Position p z X s) (hq : Position q z X t)
    (hs : s ≤ 2*t) (ht : t ≤ 2*s) (ho : IsOpen F)
    (he : ∀ i ∈ X, i ∈ E ↔ z i ∈ F)
    {K : Finset ℂ} (hk : Net (frontier F) (min s t) K) (hr : 0 ≤ r)
    (hf : Refinement.Ignores X f) (hm : Local p q E X f r) (hn : Local q p E X f r) :
    |edge (q.project (p.energy f)) E - edge (p.project (q.energy f)) E| ≤
      2*K.card*multiplier 40 40*r := by
  have hd {w : ℝ} (hw : min s t ≤ w) : Net (frontier F) w K := by
    intro u hu
    obtain ⟨v,hv,hh⟩ := hk u hu
    exact ⟨v,hv,hh.trans hw⟩
  refine (compare (hp.covers (hd (min_le_left ..)) ho he)
    (hq.covers (hd (min_le_right ..)) ho he) (hp.fits hq hs) (hq.fits hp ht) hf hr hm hn).trans ?_
  have hu : ((K.image (digits s)).card:ℝ) + (K.image (digits t)).card ≤ 2*K.card := by
    rw [two_mul]
    exact add_le_add (Nat.cast_le.mpr Finset.card_image_le) (Nat.cast_le.mpr Finset.card_image_le)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (multiplier_pos _ _).le) hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Boundary
