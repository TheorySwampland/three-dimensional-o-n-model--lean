module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Band.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Absorb the losses returned by the two terminal comparisons at the scale of each individual order. Only the same-order scalar difference is charged to the current band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band

open Filter Finset
open Real (exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ]
    {K j k h i n : ℕ} {a δ P C : ℝ}

variable {ρ F₀ A T M Z η : ℝ}

def lower (a P : ℝ) (j h : ℕ) :=
  2*(P+1)*(exp (-(a*j))*level a j h)

theorem lower_nonneg (hP : 0 ≤ P) (a : ℝ) (j h : ℕ) :
    0 ≤ lower a P j h :=
  mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (level_pos ..).le)

theorem enough (hP : 0 ≤ P) (ha : 0 ≤ a) (hi : i < h) (j : ℕ) :
    2*(P+1)*level a j i ≤ lower a P j h :=
  mul_le_mul_of_nonneg_left (increase ha hi j) (by positivity)

structure Debit (κ : Type) [Fintype κ] (j n k : ℕ) (a ρ F₀ A T M Z η : ℝ) : Prop where
  nonneg : 0 ≤ ρ
  decay : ρ < 1
  positive : 0 ≤ A
  constant : 0 ≤ Z
  weak : 0 ≤ η
  second : 0 ≤ M
  first : 0 ≤ T
  entrance : F₀+T+M ≤ slack a * exp (a*j)
  change : Fintype.card κ * (k:ℝ) * (A*(1-ρ)⁻¹) ≤ slack a * exp (a*j)
  small : fraction κ n ρ Z η ≤ slack a

variable (hC : Debit κ j n k a ρ F₀ A T M Z η)
include hC

theorem Debit.cost (ha : 0 < a) (hP : 0 ≤ P) (hk : h ≤ k) :
    budget κ h ρ F₀ A (lower a P j h) + T + M ≤
      (slack a + 2*slack a*(P+1))*level a j h := by
  have hd := slack_pos ha
  have ht := hC.entrance.trans (mul_le_mul_of_nonneg_left (level_ge ha.le j h) hd.le)
  have hx := mul_nonneg hC.positive (inv_nonneg.mpr (sub_nonneg.mpr hC.decay.le))
  have hh := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hk : (h:ℝ) ≤ k) (Nat.cast_nonneg (Fintype.card κ))) hx).trans hC.change
  have he := mul_le_mul_of_nonneg_right hh (lower_nonneg hP a j h)
  have h₀ : slack a * exp (a*j) * lower a P j h =
      2*slack a*(P+1)*level a j h := by
    rw [lower,Real.exp_neg]
    field_simp [Real.exp_ne_zero]
  rw [h₀] at he
  unfold budget
  linarith only [ht,he]

theorem Debit.bound (ha : 0 < a) (hP : 0 ≤ P) (hk : h ≤ k)
    {u v : ℝ} (hv : 0 ≤ v) (hu : u ≤ P*level a j h)
    (he : v ≤ u + (budget κ h ρ F₀ A (lower a P j h) + T + fraction κ n ρ Z η*v)) :
    v ≤ 2*(P+1)*level a j h := by
  have h₁ := hC.cost ha hP hk
  have h₂ := mul_le_mul_of_nonneg_right (hC.small.trans (slack_small a)) hv
  have h₃ := mul_le_mul_of_nonneg_right (slack_small a) (level_pos a j h).le
  have h₄ := mul_le_mul_of_nonneg_right h₃ hP
  linarith only [h₁,h₂,h₃,h₄,he,hu,hC.second,mul_nonneg hP (level_pos a j h).le,
    level_pos a j h]

theorem Debit.advance (ha : 0 < a) (hP : 0 ≤ P) (hk : h ≤ k)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2*(P+1)*level a j h) :
    2*budget κ h ρ F₀ A (lower a P j h) + T + M + 2*fraction κ n ρ Z η*v ≤
      (10*slack a + 8*slack a*P)*level a j h := by
  have h₁ := hC.cost ha hP hk
  have h₂ := mul_le_mul hC.small hv' hv (slack_pos ha).le
  linarith only [h₁,h₂,hC.first,hC.second]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Band
end
