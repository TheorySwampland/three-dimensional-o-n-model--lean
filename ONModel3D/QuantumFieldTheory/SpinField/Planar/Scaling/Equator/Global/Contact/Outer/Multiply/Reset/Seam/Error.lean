module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Seam.Action

/-! The cost of dropping the seam is the left redraw error plus
the weighted fluctuation of the conditional label forecasts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam

open Finset Matrix Loop.Time.Light
open scoped Matrix.Norms.L2Operator

variable {X S Z R I : Type} [Fintype X] [Fintype S] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq S] [DecidableEq Z] [DecidableEq R] [DecidableEq I] [Fintype I]
    {p : Table X S Z R}

omit [DecidableEq X] [DecidableEq R] in
private theorem sum_redrawn_sq (hp : ∀ w r, 0 ≤ p w r) (a : (X × S) × Z → I) :
    (∑ r, ∑ w, ‖((small p - large p) *ᵥ (fun v => (redrawAmplitude p a v r : ℂ))) w‖ ^ 2) ≤
      (Fintype.card I : ℝ) * forecastError p a := by
  have hrow (w : (X × S) × Z) : (Real.sqrt (Clamp.row p w)) ^ 2 = Clamp.row p w :=
    Real.sq_sqrt (sum_nonneg fun r _ => hp w r)
  simp only [diff_action hp,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,hrow]
  rw [sum_comm]
  calc
    _ ≤ ∑ w, (Clamp.row p w * (∑ i, delta p a w.1.2 w.2 i ^ 2)) * Fintype.card I := by
      refine sum_le_sum fun w _ => ?_
      have hw : 0 ≤ Clamp.row p w := sum_nonneg fun r _ => hp w r
      let d (i : I) := delta p a w.1.2 w.2 i
      let f (r : R) (i : I) := Real.sqrt (exteriorGiven p a i w.2 r)
      calc
        _ ≤ ∑ r, (Clamp.row p w * (∑ i, d i ^ 2)) * (∑ i, f r i ^ 2) := by
          refine sum_le_sum fun r _ => ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ d (f r)) hw
        _ ≤ _ := by
          rw [← mul_sum,sum_comm (f := fun r i => f r i ^ 2)]
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hw (sum_nonneg fun _ _ => sq_nonneg _))
          have he (i : I) : (∑ r, f r i ^ 2) ≤ 1 := by
            simp only [f,Real.sq_sqrt (exteriorGiven_nonneg hp a _ _ _)]
            exact exteriorGiven_total p a i w.2
          have hc : (∑ _ : I, (1 : ℝ)) = (Fintype.card I : ℝ) := by simp
          exact (sum_le_sum (s := (univ : Finset I)) fun i _ => he i).trans_eq hc
    _ = _ := by rw [← sum_mul,mul_comm]; rfl

theorem error_sq (hp : ∀ w r, 0 ≤ p w r) (a : (X × S) × Z → I) :
    let ψ := Wave.embed (p.map fun z => (Real.sqrt z : ℂ))
    ‖Wave.rows R (small p) ψ - Wave.rows R (large p) ψ‖ ^ 2 ≤
      8 * tvError p a + 2 * Fintype.card I * forecastError p a := by
  let P := p.map fun z => (Real.sqrt z : ℂ)
  let A := toEuclideanCLM (𝕜 := ℂ) (n := (X × S) × Z) (large p)
  let B := toEuclideanCLM (𝕜 := ℂ) (n := (X × S) × Z) (small p)
  let K := B - A
  let ψ (r : R) := amplitudeVector fun w => Real.sqrt (p w r)
  let φ (r : R) := amplitudeVector fun w => redrawAmplitude p a w r
  have hK : ‖K‖ ≤ 2 := by
    refine (norm_sub_le B A).trans ?_
    rw [show ‖B‖ = ‖small p‖ from l2_opNorm_toEuclideanCLM _,show ‖A‖ = ‖large p‖ from l2_opNorm_toEuclideanCLM _]
    calc
      _ ≤ 1 + 1 := add_le_add (norm_small_le_one hp) (norm_large_le_one hp)
      _ = _ := by norm_num
  have hφ : (∑ r, ‖K (φ r)‖ ^ 2) ≤ Fintype.card I * forecastError p a := by
    simp only [EuclideanSpace.norm_sq_eq]
    refine (show (∑ r, ∑ w, ‖K (φ r) w‖ ^ 2) = ∑ r, ∑ w,
      ‖((small p - large p) *ᵥ (fun v => (redrawAmplitude p a v r : ℂ))) w‖ ^ 2 from ?_).trans_le
      (sum_redrawn_sq hp a)
    refine sum_congr rfl fun r _ => sum_congr rfl fun w _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) ?_
    rw [show K = toEuclideanCLM (𝕜 := ℂ) (n := (X × S) × Z) (small p - large p) from (map_sub _ _ _).symm]
    rfl
  have hψ : (∑ r, ‖ψ r - φ r‖ ^ 2) ≤ tvError p a := by
    simpa only [ψ,φ,amplitudeVector_sub,amplitudeVector_norm_sq] using redrawAmplitude_error hp a
  have hsum : (∑ r, ‖K (ψ r)‖ ^ 2) ≤ 8 * tvError p a + 2 * Fintype.card I * forecastError p a := by
    calc
      _ ≤ ∑ r, (8 * ‖ψ r - φ r‖ ^ 2 + 2 * ‖K (φ r)‖ ^ 2) := by
        refine sum_le_sum fun r _ => ?_
        have he : K (ψ r) = K (ψ r - φ r) + K (φ r) := by rw [map_sub,sub_add_cancel]
        have hb : ‖K (ψ r)‖ ≤ 2 * ‖ψ r - φ r‖ + ‖K (φ r)‖ := by
          rw [he]
          exact (norm_add_le _ _).trans (add_le_add
            ((K.le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) le_rfl)
        refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
        nlinarith only [sq_nonneg (2 * ‖ψ r - φ r‖ - ‖K (φ r)‖)]
      _ ≤ _ := by
        simp only [sum_add_distrib,← mul_sum]
        rw [mul_assoc (2 : ℝ) (Fintype.card I : ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_left hψ (by norm_num))
          (mul_le_mul_of_nonneg_left hφ zero_le_two)
  change ‖Wave.rows R (small p) (Wave.embed P) - Wave.rows R (large p) (Wave.embed P)‖ ^ 2 ≤ _
  rw [Wave.rows_embed,Wave.rows_embed,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type_right]
  refine le_trans ?_ hsum
  refine sum_le_sum fun r _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine sum_le_sum fun w _ => ?_
  change ‖(small p * P) w r - (large p * P) w r‖ ^ 2 ≤ ‖(B (ψ r) - A (ψ r)) w‖ ^ 2
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam
end
