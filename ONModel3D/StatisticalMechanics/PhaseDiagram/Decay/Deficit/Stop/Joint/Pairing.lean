module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Single
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Cauchy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Group
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Equation
import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy for the columns of a walk, positive/change.md (5). The two factors can use
different laws since the wide density dominates the kept density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk

open MeasureTheory Finset Matrix Report

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  {k : ℕ} {ξ : Record K} {F G : Ω → ℝ}

theorem Tame.sq (hF : Tame μ F) : Tame μ fun ω => F ω ^ 2 := by
  simpa only [_root_.sq] using hF.mul hF

theorem mean_nonneg (hF : ∀ ω, 0 ≤ F ω) : 0 ≤ T.mean k ξ F :=
  div_nonneg (integral_nonneg fun ω => mul_nonneg (T.density_nonneg k ξ ω) (hF ω))
    (T.mass_nonneg k ξ)

theorem mean_mono (hF : Tame μ F) (hG : Tame μ G) (h : ∀ ω, F ω ≤ G ω) :
    T.mean k ξ F ≤ T.mean k ξ G :=
  ratio_mono (T.density_integrable _ _) (T.density_nonneg _ _) (T.mass_nonneg _ _) hF hG h

theorem mean_add (hF : Tame μ F) (hG : Tame μ G) :
    T.mean k ξ (fun ω => F ω + G ω) = T.mean k ξ F + T.mean k ξ G := by
  simp only [mean,mul_add]
  rw [integral_add (hF.integrable (T.density_integrable _ _))
    (hG.integrable (T.density_integrable _ _)),add_div]

theorem mean_scale (a : ℝ) :
    T.mean k ξ (fun ω => a * F ω) = a * T.mean k ξ F := by
  simp only [mean,mul_left_comm (T.density _ _ _) a,integral_const_mul,mul_div_assoc]

theorem mean_mul_sq_le (hF : Tame μ F) (hG : Tame μ G) :
    (T.mean k ξ fun ω => F ω * G ω)^2 ≤
      (T.mean k ξ fun ω => F ω ^ 2) * (T.mean k ξ fun ω => G ω ^ 2) := by
  have h (t : ℝ) : 0 ≤ T.mean k ξ (fun ω => F ω ^ 2) * (t*t) +
      2 * T.mean k ξ (fun ω => F ω * G ω) * t + T.mean k ξ (fun ω => G ω ^ 2) := by
    have h₁ := T.mean_nonneg (k := k) (ξ := ξ) (F := fun ω => (t * F ω + G ω)^2)
      fun _ => sq_nonneg _
    have h₂ : (fun ω => (t * F ω + G ω)^2) =
        fun ω => (t*t) * F ω ^ 2 + (2*t) * (F ω * G ω) + G ω ^ 2 := by
      funext ω
      ring
    have h₃ := (Tame.const (t*t)).mul hF.sq
    have h₄ := (Tame.const (2*t)).mul (hF.mul hG)
    rw [h₂,T.mean_add (h₃.add h₄) hG.sq,T.mean_add h₃ h₄,T.mean_scale,T.mean_scale] at h₁
    linarith
  have h₁ := discrim_le_zero h
  rw [discrim] at h₁
  linarith

theorem mean_abs_sq_le (hF : Tame μ F) (hm : T.mass k ξ ≠ 0) :
    (T.mean k ξ fun ω => |F ω|)^2 ≤ T.mean k ξ (fun ω => F ω ^ 2) := by
  have h₁ := T.mean_mul_sq_le (k := k) (ξ := ξ) hF.abs (Tame.const 1)
  simpa only [one_pow,mul_one,sq_abs,mean_one hm] using h₁

theorem mean_le_wide (hF : Tame μ F) (hf : ∀ ω, 0 ≤ F ω) :
    T.mean k ξ F ≤ T.wide k ξ F :=
  div_le_div_of_nonneg_right (integral_mono (hF.integrable (T.density_integrable _ _))
    (hF.integrable (T.shadow_integrable _ _)) fun ω =>
      mul_le_mul_of_nonneg_right (T.density_le _ _ _) (hf ω)) (T.mass_nonneg _ _)

/-- The conditional comparison with every linear combination of a weighted table. -/
theorem single_form {Y : Type} [Fintype Y] (w : Y → ℝ) (a : Y → Entry V)
    {Q : V → Ω → ℝ} (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F)
    (k : ℕ) (ξ : Record K) (z : Y → ℝ) :
    (z ⬝ᵥ (fun y => w y * T.single Q F k ξ (a y))) ^ 2 ≤ (T.mean k ξ fun ω => F ω ^ 2) *
      (z ⬝ᵥ (Endpoint.groupMatrix w a (T.pairTable Q k ξ)) *ᵥ z) := by
  let R := fun y => T.reading Q k ξ (a y)
  let W := fun ω => ∑ y, z y * w y * R y ω
  have hR (y) : Tame μ (R y) := T.tame_reading hQ k ξ (a y)
  have hW : Tame μ W := tame_sum _ fun y _ => (Tame.const _).mul (hR y)
  have hL : z ⬝ᵥ (fun y => w y * T.single Q F k ξ (a y)) =
      T.mean k ξ (fun ω => F ω * W ω) := by
    have h₁ : (fun ω => T.density k ξ ω * (F ω * W ω)) =
        fun ω => ∑ y, z y * w y * (T.density k ξ ω * (F ω * R y ω)) := by
      funext ω
      unfold W
      rw [mul_sum,mul_sum]
      exact sum_congr rfl fun y _ => by ring
    rw [mean,h₁,integral_finsetSum _ fun y _ =>
      ((hF.mul (hR y)).integrable (T.density_integrable _ _)).const_mul _,sum_div,dotProduct]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_const_mul,single,mean,← mul_assoc,← mul_div_assoc]
  have hU : T.wide k ξ (fun ω => W ω ^ 2) =
      z ⬝ᵥ (Endpoint.groupMatrix w a (T.pairTable Q k ξ)) *ᵥ z := by
    have h₁ : (fun ω => T.shadow k ξ ω * W ω ^ 2) =
        fun ω => ∑ y, ∑ y', (z y * w y * (z y' * w y')) *
          (T.shadow k ξ ω * (R y ω * R y' ω)) := by
      funext ω
      unfold W
      rw [sq,sum_mul_sum,mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun y' _ => by ring
    rw [wide,h₁,integral_finsetSum _ fun y _ => integrable_finsetSum _ fun y' _ =>
      (((hR y).mul (hR y')).integrable (T.shadow_integrable _ _)).const_mul _,sum_div]
    simp only [dotProduct,mulVec,Endpoint.groupMatrix,of_apply,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [integral_finsetSum _ fun y' _ =>
      (((hR y).mul (hR y')).integrable (T.shadow_integrable _ _)).const_mul _,sum_div]
    refine sum_congr rfl fun y' _ => ?_
    rw [integral_const_mul,pairTable,wide]
    unfold R
    ring
  rw [hL,← hU]
  exact (T.mean_mul_sq_le hF hW).trans (mul_le_mul_of_nonneg_left
    (T.mean_le_wide hW.sq fun _ => sq_nonneg _) (T.mean_nonneg fun _ => sq_nonneg _))

/-- The square sum of the column, charged to the largest singular value of the pair matrix. -/
theorem single_sq_le {Y : Type} [Fintype Y] [DecidableEq Y] (w : Y → ℝ) (a : Y → Entry V)
    {Q : V → Ω → ℝ} (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F)
    (k : ℕ) (ξ : Record K) :
    ∑ y, (w y * T.single Q F k ξ (a y)) ^ 2 ≤ (T.mean k ξ fun ω => F ω ^ 2) *
      Schatten.top (Endpoint.groupMatrix w a (T.pairTable Q k ξ)) :=
  Schatten.sum_sq_le_top (T.mean_nonneg fun _ => sq_nonneg _) (T.single_form w a hQ hF k ξ)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Walk
end
