module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pass.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The quarter norm decreases on passing to a larger algebra.
A possible increase would persist at every step of alternating
the two commutants. The vacuum vector norms stay constant, so
such an increase cannot occur. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass

open UniqueCFT.Modular
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self quarter)
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω : H} {A : H →L[ℂ] H}

theorem change_side (u : Cyclic N Ω) (v : Cyclic N.commutant Ω)
    (w : Cyclic N.commutant.commutant Ω) (X : self N) :
    ∃ Y : self N.commutant, Y.val Ω = polar (standard u v) (X.val Ω) ∧
      Row.quarter v w Y = Row.quarter u v X := by
  let J := modularConjugation (standard u v)
  have hh : J.push X.val ∈ N.commutant := by
    rw [← conjugation_image u v]
    exact J.push_mem_image X.property.1
  let Y : self N.commutant :=
    ⟨J.push X.val,hh,by rw [← J.push_star,X.property.2]⟩
  have he : Y.val Ω = polar (standard u v) (X.val Ω) := by
    change J.push X.val Ω = J.act (X.val Ω)
    rw [J.push_apply,show J.act Ω = Ω from modularConjugation_vacuum u v]
  have ht := Row.quarter_reach v w Y
  rw [he] at ht
  refine ⟨Y,he,Scalar.unique (V := fun t => (unitary (standard v w) t).toLinearIsometry)
    (fun _ => motion_zero ..) (half_pos Real.pi_pos) ht (Gap.backwards (Row.upper u v X) ?_)⟩
  intro t z
  change motion (standard u v) (-t) z = motion (standard v w) t z
  rw [standard_commutant u v w,motion_complement]

theorem iterate (n : ℕ) (h : M ≤ N) (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (r : Cyclic N Ω) (t : Cyclic N.commutant Ω) (ha : A ∈ M) (hs : star A = A) :
    (n:ℝ)*(‖Quarter.test r t A (π/2)‖-‖Quarter.test u v A (π/2)‖) +
      ‖Quarter.test r t A (π/2)‖ ≤ ‖A Ω‖ := by
  induction n generalizing M N A with
  | zero =>
    rw [Nat.cast_zero,zero_mul,zero_add]
    have hg := Quarter.test_norm r t (h ha)
    rw [hs,← sq] at hg
    exact le_of_sq_le_sq hg (norm_nonneg _)
  | succ n ih =>
    have w : Cyclic N.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
    have w' : Cyclic M.commutant.commutant Ω := by rwa [VonNeumannAlgebra.commutant_commutant]
    let X : self N := ⟨A,h ha,hs⟩
    obtain ⟨Y,he,h₁⟩ := change_side r t w X
    have hz := ih (anti h) t w v w' Y.property.1 Y.property.2
    have h₂ := (inner_self_eq_norm_sq (𝕜 := ℂ) (Row.quarter r t X)).symm
    rw [Row.quarter_inner,← he] at h₂
    have h₃ := norm_inner_le_norm (𝕜 := ℂ) (Quarter.test u v A (π/2))
      (Quarter.test v w' Y.val (π/2))
    rw [Gap.opposite u v w' ha (anti h Y.property.1),hs,Y.property.2] at h₃
    have h₄ := h₂.trans_le ((Complex.re_le_norm _).trans h₃)
    rw [he,(polar _).norm_map] at hz
    change ‖Quarter.test r t A (π/2)‖^2 ≤ _ at h₄
    have h₅ : 2*‖Quarter.test r t A (π/2)‖ ≤
        ‖Quarter.test u v A (π/2)‖+‖Quarter.test v w' Y.val (π/2)‖ := by
      apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      linarith only [h₄,sq_nonneg (‖Quarter.test u v A (π/2)‖-‖Quarter.test v w' Y.val (π/2)‖)]
    change Quarter.test t w Y.val (π/2) = Quarter.test r t A (π/2) at h₁
    rw [h₁] at hz
    rw [Nat.cast_succ]
    change _ ≤ ‖A Ω‖ at hz
    linarith only [hz,h₅,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg n)]

theorem monotone (h : M ≤ N) (u : Cyclic M Ω) (v : Cyclic M.commutant Ω)
    (r : Cyclic N Ω) (t : Cyclic N.commutant Ω) (ha : A ∈ M) (hs : star A = A) :
    ‖Quarter.test r t A (π/2)‖ ≤ ‖Quarter.test u v A (π/2)‖ := by
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt
    (‖A Ω‖ / (‖Quarter.test r t A (π/2)‖-‖Quarter.test u v A (π/2)‖))
  rw [div_lt_iff₀ (sub_pos.mpr hh)] at hn
  linarith only [iterate n h u v r t ha hs,hn,norm_nonneg (Quarter.test r t A (π/2))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Pass
