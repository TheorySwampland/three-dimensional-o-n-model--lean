module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Square

/-! Uniform first moments in the actual free reference boxes.
The normalization by each projection cell's own cardinality
also works for cells containing few or no lattice sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open MeasureTheory StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width)
open Letter.Window (Near)
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s : Finset Site} {c i : Site} {L : ℕ}

theorem variance_le (hν : IsFreeBoundaryState betaChi ν) (hs : s ⊆ Block.tile c L i) :
    Signal.variance ν s (fun _ => coefficient ν L s) ≤ 1 := by
  have hX := Threshold.boxSum_pos hν (width L)
  have hd (x : Site) (hx : x ∈ s) (y : Site) (hy : y ∈ s) : y-x ∈ box (width L) := by
    rw [mem_box_norm,← dist_eq_norm,width]
    push_cast
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (Block.tile_dist (hs hy)) (Block.tile_dist (hs hx))).trans (by linarith))
  have hc : 0 ≤ coefficient ν L s := by unfold coefficient; positivity
  refine (Signal.variance_le_card hν hd hc (fun _ _ => (abs_of_nonneg hc).le)).trans ?_
  by_cases he : s.card = 0
  · rw [he,Nat.cast_zero,zero_mul]
    exact zero_le_one
  have ht : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)
  rw [coefficient,mul_pow,inv_pow,inv_pow,Real.sq_sqrt ht.le,Real.sq_sqrt hX.le]
  exact le_of_eq (by field_simp)

theorem signal_mean (hν : IsFreeBoundaryState betaChi ν) (hs : s ⊆ Block.tile c L i)
    {Λ : Finset Site} (hΛ : s ⊆ Λ) (k : Fin 2) :
    (∫ σ, |Signal.field s (fun _ => coefficient ν L s) k σ|
      ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) ≤ 1 := by
  let w := fun _ : Site => coefficient ν L s
  have h := Signal.integral_even_volume_le hν hΛ w k 1
  norm_num only [Nat.factorial_one,Nat.cast_one,one_mul,mul_one,pow_one] at h
  have hh := (integral_abs_sq_le _ (Signal.continuous_field s w k)).trans
    (h.trans (variance_le hν hs))
  exact le_trans (le_abs_self _) ((sq_le_sq.mp (hh.trans_eq (one_pow 2).symm)).trans_eq abs_one)

theorem read_mean (hν : IsFreeBoundaryState betaChi ν) (c : Site) (L q r : ℕ) (v : Site)
    (b : Near) (k : Row q r × Fin 2) :
    (∫ σ, |read ν c L q r (v+b.val) σ k| ∂(free c L v).toMeasure) ≤ 1 := by
  rw [free,Block.Band.law_eq]
  refine signal_mean hν (subset_tile (j := k.1) (i := v + b.val) (c := c) (L := L)) ?_ k.2
  refine (cell_inside (c := c) (L := L) (v := v) (q := q) (r := r) (b,k.1)).trans ?_
  exact (Block.Band.ball_subset_domain (by decide : 3 ≤ 4)).trans
    (Finset.map_subset_map.mpr (Cut.box_subset (by omega)))

def bound (q r : ℕ) := (Fintype.card (Near × Row q r × Fin 2) : ℝ)

theorem bound_nonneg (q r : ℕ) : 0 ≤ bound q r := Nat.cast_nonneg _

private theorem norm_le_row {B J : Type} [Fintype B] [Fintype J] (F : B → J → ℝ) :
    ‖F‖ ≤ ∑ u : B × J, |F u.1 u.2| := by
  have h : 0 ≤ ∑ u : B × J, |F u.1 u.2| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (pi_norm_le_iff_of_nonneg h).mpr fun b => (pi_norm_le_iff_of_nonneg h).mpr fun k => ?_
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun u : B × J => |F u.1 u.2|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (b,k))

theorem moment (hν : IsFreeBoundaryState betaChi ν) (c : Site) (L q r : ℕ) (v : Site) :
    (window ν c L q r).Moment v (bound q r) := by
  let μ := (free c L v).toMeasure
  let f (u : Near × Row q r × Fin 2) (σ : Ω) := |read ν c L q r (v+u.1.val) σ u.2|
  have hi (u : Near × Row q r × Fin 2) (_ : u ∈ Finset.univ) : Integrable (f u) μ := by
    have hf : Continuous (f u) :=
      ((continuous_apply u.2).comp (continuous_read ν c L q r (v + u.1.val))).abs
    exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Continuous ((window ν c L q r).localRead v) :=
    continuous_pi fun b => continuous_read ν c L q r (v + b.val)
  have hu := hj.norm.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  refine ⟨hu,(integral_mono hu (integrable_finsetSum _ hi) ?_).trans ?_⟩
  · exact fun σ => norm_le_row ((window ν c L q r).localRead v σ)
  rw [integral_finsetSum _ hi]
  refine (Finset.sum_le_card_nsmul _ _ (1:ℝ)
    (fun u _ => read_mean hν c L q r v u.1 u.2)).trans_eq ?_
  simp only [Finset.card_univ,nsmul_eq_mul,mul_one,bound]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
end
