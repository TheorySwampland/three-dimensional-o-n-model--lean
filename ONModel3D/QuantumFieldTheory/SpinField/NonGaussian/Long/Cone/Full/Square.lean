module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Eventual
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Value

/-! The square of the clock minus one is nonnegative. In the limit this bounds the measure without marks from below. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Bridge Threshold State Long.Cone.Flow
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ → ℕ} {M : ℕ}
  {𝒰 : Filter ℕ} {S : ℕ → Arrival} {h₀ k : Measure Space} {U : Space → ℝ} {φ ζ : Space → ℝ}

theorem square [𝒰.NeBot] (hS : ∀ i, (S i).Ready M (v i)) (hE : Ended ν v 𝒰 S h₀)
    (hC : Carried ν v 𝒰 S U k) (hφ : Window φ 7) (hζ : Window ζ 7) :
    0 ≤ target h₀ k U [] φ - 2*target h₀ k U [ζ] φ + target h₀ k U [ζ,ζ] φ := by
  have h₁ := hC.2 [ζ] φ (List.cons_ne_nil _ _) (by simpa using hζ) hφ
  have h₂ := hC.2 [ζ,ζ] φ (List.cons_ne_nil _ _) (by simpa using hζ) hφ
  refine ge_of_tendsto (((hE.2 φ hφ).sub (h₁.const_mul 2)).add h₂) (.of_forall fun i => ?_)
  have hi (L : List (Space → ℝ)) (b : ↥(S i).box) : Integrable (fun t : History ↥(S i).box =>
      clocks (S i) ν (v i) L (t 0)) (Marked.law (S i).graph (S i).q (S i).a b) :=
    Chain.integrable_end _ (hS i).intact.nonneg _ b (continuous_clocks (S i) ν (v i) L)
  have he : reading (S i) ν (v i) [] φ - 2*reading (S i) ν (v i) [ζ] φ + reading (S i) ν (v i) [ζ,ζ] φ =
      (∑ b, φ (place (v i) (S i).o b.val) * ∫ t, (1 - tick (S i) ν (v i) ζ (t 0))^2
        ∂Marked.law (S i).graph (S i).q (S i).a b) / (S i).row (v i) := by
    simp only [reading]
    rw [mul_div_assoc',← sub_div,← add_div,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine congrArg (· / _) (Finset.sum_congr rfl fun b _ => ?_)
    have hs : ∫ t, (1 - tick (S i) ν (v i) ζ (t 0))^2 ∂Marked.law (S i).graph (S i).q (S i).a b =
        (∫ t, clocks (S i) ν (v i) [] (t 0) ∂Marked.law (S i).graph (S i).q (S i).a b) -
          2*(∫ t, clocks (S i) ν (v i) [ζ] (t 0) ∂Marked.law (S i).graph (S i).q (S i).a b) +
            ∫ t, clocks (S i) ν (v i) [ζ,ζ] (t 0) ∂Marked.law (S i).graph (S i).q (S i).a b := by
      have e₁ := integral_sub (hi [] b) ((hi [ζ] b).const_mul 2)
      have e₂ := integral_add ((hi [] b).sub ((hi [ζ] b).const_mul 2)) (hi [ζ,ζ] b)
      simp only [Pi.sub_apply] at e₂
      rw [← integral_const_mul,← e₁,← e₂]
      refine integral_congr_ae (.of_forall fun t => ?_)
      simp only [clocks_cons,clocks_nil]
      ring
    rw [hs]
    ring
  change 0 ≤ reading (S i) ν (v i) [] φ - 2*reading (S i) ν (v i) [ζ] φ + reading (S i) ν (v i) [ζ,ζ] φ
  rw [he]
  exact div_nonneg (Finset.sum_nonneg fun b _ => mul_nonneg (hφ.nonneg _)
    (integral_nonneg fun _ => sq_nonneg _)) (hS i).row_pos.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
