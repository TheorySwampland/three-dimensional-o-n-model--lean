module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Coarse.Rate

/-! # Uniform support and cutoff conditions for small mesh fractions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Stress.Fixed.Construction.Response.Coarse (positive tail absorb log_tends)
open scoped Topology

variable {g : ℕ → ℝ} {A C γ c ε T : ℝ} {m b L : ℕ}

theorem small (hγ : 1 < A * γ) (hc : 0 < c) (hε : 0 < ε)
    (hε' : ε ≤ 1) (q : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ t ∈ Set.Ioc (0:ℝ) τ, t ≤ 1 ∧
      Real.exp (-(c * depth A t^γ)) ≤ t^4 ∧
      t ^ ε * depth A t ^ (q+16) ≤ t^(ε/2) ∧ t * depth A t ≤ t^(ε/2) := by
  have ha : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≤ 1 ∧
      Real.exp (-(c * depth A t^γ)) ≤ t^4 ∧
      t ^ ε * depth A t ^ (q+16) ≤ t^(ε/2) ∧ t * depth A t ≤ t^(ε/2) := by
    filter_upwards [positive, Response.Coarse.small, tail hγ hc 3,
      absorb hε A (q+16), absorb zero_lt_one A 1,log_tends.eventually_ge_atTop 0]
      with t ht h₁ h₂ h₃ h₄ h₅
    refine ⟨h₁,?_,h₃,?_⟩
    · rw [Real.rpow_neg ht.le, Real.rpow_ofNat, inv_mul_le_iff₀ (by positivity),
        ← pow_succ] at h₂
      rw [depth, ← Real.rpow_mul (by positivity)]
      exact h₂
    rw [Real.rpow_one,Real.rpow_one] at h₄
    exact h₄.trans (Real.rpow_le_rpow_of_exponent_ge ht h₁ (by linarith only [hε']))
  exact mem_nhdsGT_iff_exists_Ioc_subset.mp ha

theorem room (hC : 102 ≤ C) (hM : 1 ≤ depth A (g m)) (hℓ : 8 ≤ length g m)
    (hT : 1 ≤ T) (h₁ : (m:ℝ) ≤ T*L)
    (h₂ : g m * depth A (g m) ≤ g m ^ ε)
    (h₃ : T * g m ^ ε ≤ 1 / (2 * ratio C b)) :
    2 * reach b (support g C A m) ≤ L := by
  have hR := zero_lt_one.trans_le (ratio_one hC b)
  have ht : 0 < g m := pos_of_mul_pos_right (by exact (by positivity : 0 < length g m))
    (Nat.cast_nonneg _)
  have hT' := zero_lt_one.trans_le hT
  rw [le_div_iff₀ (by positivity)] at h₃
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (reach_le hC hM hℓ b) zero_le_two).trans ?_
  rw [length, mul_assoc (m:ℝ)]
  calc
    _ ≤ 2 * (ratio C b * (T * L * g m ^ ε)) := by gcongr
    _ = T * g m ^ ε * (2 * ratio C b) * L := by ring
    _ ≤ _ := mul_le_of_le_one_left (Nat.cast_nonneg _) h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
