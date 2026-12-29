module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Filter

/-! # Mean absolute convergence of a finite product

For factors in the unit interval the sum of the individual errors
bounds the error in the product, without independence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open MeasureTheory Filter
open scoped Topology

variable {I Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}

theorem product_error {p q : I → ℝ}
    (hp : ∀ i, p i ∈ Set.Icc (0:ℝ) 1) (hq : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
    (s : Finset I) :
    |(∏ i ∈ s, p i) - ∏ i ∈ s, q i| ≤ ∑ i ∈ s, |p i - q i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hs := Finset.prod_nonneg (s := s) (f := p) (fun k _ => (hp k).1)
    have ht := Finset.prod_le_one₀ (s := s) (f := p)
      (fun k _ => (hp k).1) (fun k _ => (hp k).2)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    refine (abs_sub_le _ (q i * ∏ k ∈ s, p k) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul,abs_mul,abs_of_nonneg hs]
      exact mul_le_of_le_one_right (abs_nonneg _) ht
    rw [← mul_sub,abs_mul,abs_of_nonneg (hq i).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hq i).2).trans ih

theorem product [Fintype I] {f : I → ℕ → Ξ → ℝ} {g : I → Ξ → ℝ}
    (hf : ∀ i n, Integrable (f i n) ρ) (hg : ∀ i, Integrable (g i) ρ)
    (hF : ∀ i n, ∀ᵐ ξ ∂ρ, f i n ξ ∈ Set.Icc (0:ℝ) 1)
    (hG : ∀ i, ∀ᵐ ξ ∂ρ, g i ξ ∈ Set.Icc (0:ℝ) 1)
    (ht : ∀ i, Tendsto (fun n => ∫ ξ, |f i n ξ - g i ξ| ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, |(∏ i, f i n ξ) - ∏ i, g i ξ| ∂ρ) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ∑ i, ∫ ξ, |f i n ξ - g i ξ| ∂ρ) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => ht i)
  refine squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hs
  have hi (i) : Integrable (fun ξ => |f i n ξ - g i ξ|) ρ := ((hf i n).sub (hg i)).abs
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (integrable_finsetSum _ fun i _ => hi i) ?_
  filter_upwards [ae_all_iff.mpr fun i => hF i n,ae_all_iff.mpr hG] with ξ hξ hξ'
  exact product_error hξ hξ' _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
