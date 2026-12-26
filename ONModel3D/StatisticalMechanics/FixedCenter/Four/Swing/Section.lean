module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Derivative

/-! Every angle gives an integrable pressure and an integrable total rate. One-sided slopes also bound the derivative at both endpoints of the rotation interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

theorem derivative_bound {f : ℝ → ℝ} {a b x d : ℝ} {L : ℝ≥0} (hab : a < b)
    (hx : x ∈ Set.Icc a b) (hl : LipschitzOnWith L f (Set.Icc a b)) (hd : HasDerivAt f d x) :
    ‖d‖ ≤ L := by
  have h (y : ℝ) (hy : y ∈ Set.Icc a b) (hne : y ≠ x) : ‖slope f x y‖ ≤ L := by
    rw [slope_def_field, norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hne))]
    exact hl.norm_sub_le hy hx
  obtain ⟨h₁,h₂⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd
  rcases hx.1.eq_or_lt with hx' | hx'
  · subst x
    apply le_of_tendsto h₂.norm
    filter_upwards [Icc_mem_nhdsGT hab,self_mem_nhdsWithin] with y hy hy'
    exact h y hy (show a < y from hy').ne'
  apply le_of_tendsto h₁.norm
  filter_upwards [Icc_mem_nhdsLT hx',self_mem_nhdsWithin] with y hy hy'
  exact h y ⟨hy.1,hy.2.trans hx.2⟩ (show y < x from hy').ne

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E]
variable (t : E → ℝ) {s K : ℝ} {ν : Measure (Snapshot N V E)} [IsFiniteMeasure ν]

theorem integrable_gain (hs : 0 < s) (hg : ∀ᵐ x ∂ν, Good G s K x)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    Integrable (fun x => G.gain t s (snapshot G θ x)) ν := by
  obtain ⟨L,hL⟩ := pressure_lipschitz G t hs K
  obtain ⟨C,hC⟩ := IsCompact.exists_bound_of_continuousOn
    (show IsCompact (box (E := E) K) from isCompact_Icc) hL.continuousOn
  have hm : Continuous (fun x => G.gain t s (snapshot G θ x)) :=
    (continuous_gain G t hs).comp
      ((Rotation.continuous_snapshot G).comp (continuous_const.prodMk continuous_id))
  refine Integrable.of_bound hm.aestronglyMeasurable C ?_
  filter_upwards [hg] with x hx
  rw [← pressure_radii]
  exact hC _ (box_mem G hx hθ)

variable [DecidableEq V] [DecidableEq E]

theorem integrable_total (hs : 0 < s) (hν : ν ≪ G.snap s) (hg : ∀ᵐ x ∂ν, Good G s K x)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) (π/2)) :
    Integrable (total G t s θ) ν := by
  obtain ⟨L,hL⟩ := uniform_lipschitz G t hs K
  have hm : Measurable (total G t s θ) := by
    simpa only [Function.comp_def, Function.uncurry] using
      (measurable_total G t hs).comp (measurable_prodMk_left (x := θ))
  refine Integrable.of_bound hm.aestronglyMeasurable (L : ℝ) ?_
  filter_upwards [hg,ae_amp_turn G hν θ] with x hx ha
  have hd := Rotation.deriv_gain G t hs x θ ha fun i =>
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ((hx θ hθ).2 i).1
  have hb := derivative_bound pi_div_two_pos hθ (hL x hx) hd
  rw [norm_neg] at hb
  exact hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end
