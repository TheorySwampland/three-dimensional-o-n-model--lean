module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word

/-! Repeated copies of the two windows use only their mutual
covariance in the pairing estimate. The resulting coefficients have
one factorial left in the denominator, including at order zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Collision Filter
open List (replicate)
open scoped Topology

variable {μ : FieldLaw 2} {A : Source}

theorem coefficient_bound (hm : RegularLaw μ) (ha : Valid A) (k : ℕ) :
    ‖coefficient μ A k‖ ≤ ‖moment μ [A 0] [A 1]‖ ^ k / (k.factorial : ℝ) := by
  let x : Label := ⟨A 0, ha 0⟩
  let y : Label := ⟨A 1, ha 1⟩
  have hb := hm.stable.bound (replicate k x) (replicate k y)
    (norm_nonneg (moment μ [A 0] [A 1])) (by
      intro a ha' b hb'
      rw [List.eq_of_mem_replicate ha', List.eq_of_mem_replicate hb']
      exact Complex.re_le_norm _)
  simp only [table, List.map_replicate, List.length_replicate, x, y] at hb
  rw [coefficient, norm_div, norm_pow, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right hb (sq_nonneg _)).trans_eq ?_
  have hk : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem coefficient_tendsto {ι : Type} {L : Filter ι} {X : ι → FieldLaw 2}
    (hl : HasFieldLimit L X μ) (A : Source) (k : ℕ) :
    Tendsto (fun i => coefficient (X i) A k) L (𝓝 (coefficient μ A k)) :=
  (tendsto_moment hl (replicate k (A 0)) (replicate k (A 1))).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
