module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Shape
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Rule

/-! Approximation in the same free reference law that is used
for every posterior score. The profiles are chosen uniformly in
the block location and the microscopic scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory StatisticalMechanics NonGaussian Critical Filter
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Piece (Row Vector)
open Block (width)
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {q r L : ℕ} {t ε : ℝ}
    {c v i : Site} {f : Row q r → RealTest}

theorem scalar (hν : IsFreeBoundaryState betaChi ν) (hq : 0 < q) (hr : 0 < r)
    (ht : 0 < t) (hR : 3*t < radius q r) (hf : Shape t f)
    (he : ∀ x y : ℝ, (2*(radius q r-3*t))^3 ≤ y → y ≤ x →
      x ≤ (2*(radius q r+2*t))^3 → discrepancy (factor (radius q r)) x y ≤ ε)
    (hL : 1 ≤ t * width L) (hi : i ∈ move v (box 3)) (c : Site) (k : Row q r × Fin 2) :
    (∫ σ, |Piece.read ν c L q r i σ k - read ν c L f i σ k| ∂(free c L v).toMeasure) ≤ ε := by
  let R := radius q r
  let s := Piece.cell c L i k.1
  let a := around c L i (center k.1) (R-2*t)
  let b := around c L i (center k.1) (R+t)
  have ha : a ⊆ s := fun _ hx =>
    inside hq hr ((lower_in hR ht hL hx).trans_lt (sub_lt_self _ ht))
  have hb : s ⊆ b := fun _ hx => upper_in hL (enclosed hq hr hx)
  have hs : s ⊆ move (Block.center c L v) (box (20 * width L)) := by
    have hm : s ⊆ Block.ball c L v 3 := by
      intro x hx
      rw [Block.mem_ball,Block.mem_tile.mp (Piece.subset_tile hx)]
      exact hi
    exact (hm.trans (Block.Band.ball_subset_domain (by decide : 3 ≤ 4))).trans
      (Finset.map_subset_map.mpr (Cut.box_subset (by omega)))
  have hn : s.Nonempty := by
    have h : (box ⌊(R-2*t)*width L⌋₊).Nonempty :=
      ⟨0,mem_box_norm.mpr (by simp)⟩
    have hh : a.Nonempty := h.map
    exact hh.mono ha
  obtain ⟨hl,hu⟩ := ratio_bounds c i (center k.1) hR ht hL
  rw [free,Block.Band.law_eq]
  refine (difference (w := fun x => f k.1 (point c L i x)) hν
    (Piece.subset_tile (c := c) (L := L) (i := i) (j := k.1)) hs hn ha
    (factor_pos (radius_pos hq hr)).le (fun _ _ => hf.bounded _ _)
    (fun _ hx => hf.flat _ _ (lower_in hR ht hL hx)) k.2).trans ?_
  exact he _ _ hl (ratio_mono L ha) ((ratio_mono L hb).trans hu)

private theorem sum_bound {J : Type} [Fintype J] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → J → ℝ} (hg : Continuous g)
    (h : ∀ j, (∫ σ, |g σ j| ∂μ) ≤ ε) :
    (∫ σ, ‖g σ‖ ∂μ) ≤ (Fintype.card J:ℝ)*ε := by
  have hi (j : J) (_ : j ∈ Finset.univ) : Integrable (fun σ => |g σ j|) μ :=
    ((continuous_apply j).comp hg).abs.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine (integral_mono (hg.norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (integrable_finsetSum _ hi) ?_).trans ?_
  · intro σ
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun k => |g σ k|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
  rw [integral_finsetSum _ hi]
  exact (Finset.sum_le_card_nsmul _ _ ε (fun j _ => h j)).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])

theorem approximation (hν : IsFreeBoundaryState betaChi ν)
    (hq : 0 < q) (hr : 0 < r) (hε : 0 < ε) :
    ∃ (t : ℝ) (f : Row q r → RealTest), 0 < t ∧ Shape t f ∧
      ∀ᶠ L : ℕ in atTop, ∀ (c v : Site), ∀ i ∈ move v (box 3),
      (∫ σ, ‖Piece.read ν c L q r i σ - read ν c L f i σ‖ ∂(free c L v).toMeasure) ≤ ε := by
  let N : ℝ := Fintype.card (Row q r × Fin 2)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  let d := ε / (N+1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨t,ht,hR,he⟩ := margin (radius_pos hq hr) hd
  obtain ⟨f,hf⟩ := shape ht hR
  refine ⟨t,f,ht,hf,?_⟩
  have hg : Tendsto (fun L : ℕ => t * (width L : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp
      (show Tendsto width atTop atTop from tendsto_atTop_mono
        (fun L => show L ≤ width L by unfold width; omega) tendsto_id)).const_mul_atTop ht
  filter_upwards [hg.eventually (eventually_ge_atTop 1)] with L hL
  intro c v i hi
  have hc : Continuous fun σ => Piece.read ν c L q r i σ - read ν c L f i σ :=
    (Piece.continuous_read ν c L q r i).sub (continuous_read ν c L f i)
  refine (sum_bound (μ := (free c L v).toMeasure) hc (ε := d)
    (fun k => scalar hν hq hr ht hR hf he hL hi c k)).trans ?_
  exact (mul_le_mul_of_nonneg_right (show N ≤ N+1 from le_add_of_nonneg_right zero_le_one)
    hd.le).trans_eq (mul_div_cancel₀ _ (by positivity : N+1 ≠ 0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
