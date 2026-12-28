module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Bump.Count
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Moment

/-! The cost of changing bounded coefficients on a thin set of
sites is controlled by the square root of its relative volume, in
the actual free reference box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump

open MeasureTheory StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width)
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {s Λ : Finset Site} {c i : Site} {L : ℕ}
    {w : Site → ℝ} {V : ℝ}

def unit (ν : ProbabilityMeasure Ω) (L : ℕ) (V : ℝ) :=
  V * (Real.sqrt ((width L : ℝ)^3))⁻¹ * (Real.sqrt (boxSum ν (width L)))⁻¹

theorem unit_nonneg (ν : ProbabilityMeasure Ω) (L : ℕ) (hV : 0 ≤ V) :
    0 ≤ unit ν L V := by unfold unit; positivity

theorem ratio_nonneg (L : ℕ) (s : Finset Site) : 0 ≤ ratio L s := by
  unfold ratio
  positivity

theorem scale_eq (ν : ProbabilityMeasure Ω) (L : ℕ) (V : ℝ) (hs : s.Nonempty) :
    V * Real.sqrt (ratio L s) * Piece.coefficient ν L s = unit ν L V := by
  have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hh := Real.sqrt_pos.mpr hp
  rw [ratio,Real.sqrt_div hp.le,Piece.coefficient,unit,div_eq_mul_inv]
  field_simp

theorem thin (hν : IsFreeBoundaryState betaChi ν) (hs : s ⊆ Block.tile c L i)
    (hΛ : s ⊆ Λ) (hV : 0 ≤ V) (hw : ∀ x ∈ s, |w x| ≤ unit ν L V) (k : Fin 2) :
    (∫ σ, |Signal.field s w k σ| ∂(volumeLaw betaChi Λ 0 (exterior 0)).toMeasure) ≤
      V * Real.sqrt (ratio L s) := by
  have hd (x : Site) (hx : x ∈ s) (y : Site) (hy : y ∈ s) : y-x ∈ box (width L) := by
    rw [mem_box_norm,← dist_eq_norm,width]
    push_cast
    exact (dist_triangle_right _ _ _).trans
      ((add_le_add (Block.tile_dist (hs hy)) (Block.tile_dist (hs hx))).trans (by linarith))
  have h := Signal.integral_even_volume_le hν hΛ w k 1
  norm_num only [Nat.factorial_one,Nat.cast_one,one_mul,mul_one,pow_one] at h
  have he := ((integral_abs_sq_le _ (Signal.continuous_field s w k)).trans h).trans
    (Signal.variance_le_card hν hd (unit_nonneg ν L hV) hw)
  apply le_trans (le_abs_self _)
  have hp := Threshold.boxSum_pos hν (width L)
  have hh : 0 < (width L : ℝ) := Nat.cast_pos.mpr (Block.width_pos _)
  refine (sq_le_sq.mp (he.trans_eq ?_)).trans_eq
    (abs_of_nonneg (mul_nonneg hV (Real.sqrt_nonneg _)))
  rw [mul_pow V (Real.sqrt _),Real.sq_sqrt (ratio_nonneg _ _),unit,mul_pow,mul_pow,inv_pow,
    inv_pow,Real.sq_sqrt hp.le,Real.sq_sqrt (by positivity),ratio]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Bump
end
