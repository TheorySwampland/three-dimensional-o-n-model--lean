module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Push.Measure

/-! Exact coordinate and squared-radius laws. For a suitable sign the first amplitude in the original frame loses at most the common contraction factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push

open Finset MeasureTheory Real
open Four.Stream (Graph)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open PhaseDiagram
open LeeYang (prior)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {a b c d : Fin N} {δ C : ℝ}

variable (hd : Distinct a b c d)

variable (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
include hδ hδ'

theorem sq_first (neg : Bool) (q : Spin N) :
    ‖coord a b (bump hd δ neg q)‖ ^ 2 = (1-δ) * ‖coord a b q‖ ^ 2 + δ := by
  rw [bump_eq hd hδ hδ', plane_signed hd.ab, norm_signed, Raise.sq_stage, sub_sub_cancel]

theorem coord_first (neg : Bool) (q : Spin N) :
    coord a b (bump hd δ neg q) = signed neg
      ((√((1-δ)*‖coord a b q‖^2 + δ) : ℂ) * (Normal.parts (coord a b q)).2) := by
  let y := Raise.stage hd.ab (contract_mem hδ hδ') q
  have h : ‖coord a b y‖^2 = (1-δ)*‖coord a b q‖^2 + δ := by
    unfold y
    rw [Raise.sq_stage, sub_sub_cancel]
  have h' : (Normal.parts (coord a b q)).2 = (Normal.parts (coord a b y)).2 :=
    congrArg Circle.exp (Raise.arg_stage hd.ab (contract_mem hδ hδ') q).symm
  rw [bump_eq hd hδ hδ', plane_signed hd.ab, ← h, Real.sqrt_sq (norm_nonneg _), h']
  exact congrArg (signed neg) (Normal.polar_parts (coord a b y)).symm

theorem other (neg : Bool) (q : Spin N) {k : Fin N} (ha : k ≠ a) (hb : k ≠ b) :
    (bump hd δ neg q).val k = √(1-δ) * q.val k := by
  rw [bump_eq hd hδ hδ', plane_other _ _ ha hb, Raise.stage_other _ _ _ ha hb]

theorem coord_second (neg : Bool) (q : Spin N) :
    coord c d (bump hd δ neg q) = (√(1-δ):ℂ) * coord c d q := by
  rw [coord, coord, other hd hδ hδ' _ _ hd.ac.symm hd.bc.symm,
    other hd hδ hδ' _ _ hd.ad.symm hd.bd.symm, Complex.ofReal_mul, Complex.ofReal_mul]
  ring

theorem sq_second (neg : Bool) (q : Spin N) :
    ‖coord c d (bump hd δ neg q)‖ ^ 2 = (1-δ) * ‖coord c d q‖ ^ 2 := by
  rw [coord_second hd hδ hδ', norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith : 0 ≤ 1-δ)]

theorem first_bounds (neg : Bool) (q : Spin N) :
    δ ≤ ‖coord a b (bump hd δ neg q)‖^2 ∧
      ‖coord a b (bump hd δ neg q)‖^2 ≤ δ + ‖coord a b q‖^2 := by
  rw [sq_first hd hδ hδ', add_comm]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (by linarith) (sq_nonneg _)),
    add_le_add_right (mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ hδ.le)) _⟩

theorem exists_sign (q : Spin N) (x y : ℝ) :
    ∃ neg, √(1-δ) * ‖(x:ℂ)*coord a b q + (y:ℂ)*coord c d q‖ ≤
      ‖(x:ℂ)*coord a b (bump hd δ neg q) + (y:ℂ)*coord c d (bump hd δ neg q)‖ := by
  have hr : √(1-δ) * ‖coord a b q‖ ≤ √((1-δ) * ‖coord a b q‖^2 + δ) := by
    rw [← sq_le_sq₀ (by positivity) (sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by linarith : 0 ≤ 1-δ), Real.sq_sqrt
        (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) hδ.le)]
    exact le_add_of_nonneg_right hδ.le
  obtain ⟨neg,h⟩ := sign_exists (coord a b q) (coord c d q) hr x y
  refine ⟨neg,?_⟩
  rw [coord_first hd hδ hδ', coord_second hd hδ hδ']
  exact h

theorem undo_exists (θ : ℝ) (q : Spin N) :
    ∃ neg, √(1-δ) * ‖coord a b q‖ ≤ ‖coord a b (undo hd θ δ neg q)‖ := by
  have he (p : Spin N) : coord a b (rotate hd (-θ) p) =
      (cos θ:ℂ) * coord a b p + (sin θ:ℂ) * coord c d p := by
    rw [rotate_first, cos_neg, sin_neg, Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
  obtain ⟨neg,h⟩ := exists_sign hd hδ hδ' (rotate hd θ q) (cos θ) (sin θ)
  rw [← he, ← he, rotate_neg] at h
  exact ⟨neg,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Push
end
