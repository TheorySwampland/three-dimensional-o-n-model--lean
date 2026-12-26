module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis.Endpoint

/-! The middle step of the five-plane comparison, centerstep/axis.md (4).
For every fixed table of four-axis lengths, a quadratic field can be moved
between the two planes at fourth-power cost bounded by a radial harmonic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis

open MeasureTheory Split
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {J : E → ℝ} {d : V → ℝ} {s : ℝ}

/-- The radial moment in the field on the first plane is nonnegative. -/
theorem radial_nonneg (hJ : ∀ e, 0 ≤ J e) (hd : d ∈ Set.Icc 0 1) (hs : 0 ≤ s) :
    0 ≤ ∫ q, base u v J d (x d q) * Real.exp (s * ∑ i, x d q i) *
      ∑ i, four (x d q i) ((d - x d q) i) := by
  let G : Model V E := ⟨u, v, J, d, s, hJ, hd, hs⟩
  have h := G.mean_radial_nonneg
  rw [G.mean_radial] at h
  rw [le_div_iff₀ (LeeYang.partition_pos (G.continuous_action 0)), zero_mul] at h
  exact h

/-- Dual angular transport bound. The two endpoint weights have equal mass,
so the estimate is stated before normalization. -/
theorem dual (hJ : ∀ e, 0 ≤ J e) (hd : d ∈ Set.Icc 0 1) (hs : 0 ≤ s)
    {f g : (V → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ a ∈ Set.Icc 0 d, ∀ b ∈ Set.Icc 0 d, f a - g b ≤ ∑ i, (a i - b i)^4) :
    (∫ q, base u v J d (x d q) * Real.exp (s * ∑ i, x d q i) * f (x d q)) -
    (∫ q, base u v J d (x d q) * Real.exp (s * ∑ i, (d - x d q) i) * g (x d q)) ≤
      4096 * ∫ q, base u v J d (x d q) * Real.exp (s * ∑ i, x d q i) *
        ∑ i, four (x d q i) ((d - x d q) i) := by
  let G : Model V E := ⟨u, v, J, d, s, hJ, hd, hs⟩
  have h := G.mean_dual hf hg hfg
  rw [G.mean_start hf, G.mean_end hg, G.mean_radial, ← sub_div, ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (LeeYang.partition_pos (G.continuous_action 0))).mp h

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Axis
end
