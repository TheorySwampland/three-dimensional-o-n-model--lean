module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Clock

/-! A continuous charge for near marks. Each neighbourhood
meets at most 27 grid cells. A common cut in the clock size
leaves only a sum of the high moments of individual cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open NonGaussian
open Bridge.Chain.Adaptive (tiles tile tileIndex mem_tile_index index_mem nearTiles
  nearTiles_card index_near tile_sub)
open Relative (block)
open Long.Cone.Calm (coord_close one_power tile_index_eq)
open Twist.Row.Label (clock continuous_clock)
open scoped Classical

variable {i n m : ℕ} {o : Site} {D : Finset Site}

theorem near_sum (hD : D ⊆ block o (i+n)) {R : ℕ} (hR : R ≤ 2^i)
    (x : Site) (w : Site → ℝ) (hw : 0 ≤ w) :
    visits (fun y : ↥D => w y.val) Subtype.val R x ≤
      ∑ g ∈ nearTiles o i x ∩ tiles n, ∑ y ∈ tile o i g, w y := by
  let T := nearTiles o i x ∩ tiles n
  rw [visits,← Finset.sum_subtype D (fun _ => Iff.rfl)
    (fun y => w y * (if ¬Dipole.Label.Far R x y then (1:ℝ) else 0))]
  have hs : ∀ y ∈ D, w y * (if ¬Dipole.Label.Far R x y then (1:ℝ) else 0) ≤
      ∑ g ∈ T, if y ∈ tile o i g then w y else 0 := by
    intro y hy
    have hp (g : Fin 3 → ℤ) (_ : g ∈ T) : 0 ≤ if y ∈ tile o i g then w y else 0 := by
      split
      · exact hw y
      · exact le_rfl
    split
    · rename_i hz
      rw [mul_one]
      have h₀ : tileIndex o i y ∈ T := Finset.mem_inter.mpr
        ⟨index_near (fun k => (coord_close hz k).trans (by exact_mod_cast hR)),index_mem (hD hy)⟩
      simpa only [mem_tile_index,ite_true] using Finset.single_le_sum hp h₀
    rw [mul_zero]
    exact Finset.sum_nonneg hp
  refine (Finset.sum_le_sum hs).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hy => (Finset.mem_filter.mp hy).2) (fun y _ _ => hw y)

theorem tile_sum {f : Site → ℝ} (hf : 0 ≤ f) (o : Site) (i n : ℕ) :
    ∑ g ∈ tiles n, ∑ x ∈ tile o i g, f x ≤ ∑ x ∈ block o (i+n), f x := by
  rw [← Finset.sum_biUnion]
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hf x)
    intro x hx
    obtain ⟨g,hg,hx⟩ := Finset.mem_biUnion.mp hx
    exact tile_sub hg hx
  intro g _ g' _ hgg'
  exact Finset.disjoint_left.mpr fun _ hx hx' =>
    hgg' ((tile_index_eq hx).symm.trans (tile_index_eq hx'))

variable {I : Type} {q r : I → ℝ} {P : Site → I} {κ : ℝ}

def ceiling (q : I → ℝ) (P : Site → I) (o : Site) (i n m : ℕ) (κ : ℝ) (r : I → ℝ) :=
  27 * κ + (κ^(m-1))⁻¹ * ∑ g ∈ tiles n, clock q (tile o i g) P r ^ m

theorem clock_nonneg (hr : r ≤ q) (D : Finset Site) (P : Site → I) :
    0 ≤ clock q D P r := Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hr _)

theorem near {R : ℕ} (hR : R ≤ 2^i) (hD : D ⊆ block o (i+n)) (hm : 1 ≤ m)
    (hκ : 0 < κ) : Local q D P R (ceiling q P o i n m κ) := by
  refine ⟨continuous_const.add (continuous_const.mul
    (continuous_finsetSum _ fun g _ => (continuous_clock q (tile o i g) P).pow _)),?_,?_⟩
  · intro r _ hr
    exact add_nonneg (by positivity) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => pow_nonneg (clock_nonneg hr _ _) _))
  intro r _ hr B hB x
  let T := nearTiles o i x ∩ tiles n
  have ht : T ⊆ tiles n := Finset.inter_subset_right
  have hc : (T.card:ℝ) ≤ 27 := by
    have h := Finset.card_le_card (show T ⊆ nearTiles o i x from Finset.inter_subset_left)
    rw [nearTiles_card] at h
    exact_mod_cast h
  have h₀ (g : Fin 3 → ℤ) (_ : g ∈ T) : clock q (tile o i g) P r ≤
      κ + (κ^(m-1))⁻¹ * clock q (tile o i g) P r ^ m := by
    rw [← div_eq_inv_mul]
    exact one_power (clock_nonneg hr _ _) hκ hm
  refine (near_sum hD (hB.trans hR) x (fun y => q (P y)-r (P y))
    (fun _ => sub_nonneg.mpr (hr _))).trans ((Finset.sum_le_sum h₀).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_right hc hκ.le)
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ht
      (fun g _ _ => pow_nonneg (clock_nonneg hr _ _) _)) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
