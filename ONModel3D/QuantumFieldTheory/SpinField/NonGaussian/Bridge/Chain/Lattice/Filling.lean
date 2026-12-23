module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Small

/-! The lattice mean of a continuous profile is asymptotically at most its integral, uniformly over all boxes. Small continuous remainders therefore carry small time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation
open Harmonic.Spatial (point index unit unit_pos)
open Harmonic.Volume (snap)
open Critical (mem_box_norm)
open scoped Topology
variable {Λ : Finset Site} {M : ℝ} {n L : ℕ} {ψ : Point 2 → ℝ}

theorem filling_le (hψ : Bump ψ M L) :
    Integrable (fun X => ψ (point n (index n X))) ∧
      filling Λ n ψ ≤ ∫ X, ψ (point n (index n X)) := by
  classical
  let S := (box (L*2^n)).image fun (x : Site) (_ : Unit) => x
  have hz (x : Unit → Site) (hx : x ∉ S) : ψ (point n (x ())) = 0 := by
    by_contra h0
    exact hx (Finset.mem_image.mpr ⟨x (),hψ.lattice h0,rfl⟩)
  obtain ⟨h₁,h₂⟩ := grid_integral (κ := Unit) n (fun x => ψ (point n (x ()))) S hz
  have he := MeasureTheory.volume_preserving_funUnique Unit (Point 2)
  have hi : Integrable (fun X => ψ (point n (index n X))) :=
    (he.integrable_comp_emb (MeasurableEquiv.funUnique Unit (Point 2)).measurableEmbedding).mp h₁
  refine ⟨hi,?_⟩
  have h₃ : ∫ X, ψ (point n (index n X)) = (((2:ℝ)^n)^3)⁻¹ * ∑ x ∈ box (L*2^n), ψ (point n x) := by
    rw [← he.integral_comp (MeasurableEquiv.funUnique Unit (Point 2)).measurableEmbedding]
    refine h₂.trans ?_
    rw [Fintype.card_unit,pow_one,Finset.sum_image fun x _ y _ h => congrFun h ()]
  rw [h₃,filling,div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_coe_sort Λ fun x => ψ (point n x),← Finset.sum_filter_add_sum_filter_not Λ (· ∈ box (L*2^n)),
    Finset.sum_eq_zero (s := Λ.filter (· ∉ box (L*2^n))) fun x hx => by
      by_contra h0
      exact (Finset.mem_filter.mp hx).2 (hψ.lattice h0),add_zero]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => (Finset.mem_filter.mp hx).2) fun x _ _ => hψ.nonneg _

/-- Asymptotically the mean is at most the integral. -/
theorem filling_limit (hc : Continuous ψ) (hψ : Bump ψ M L) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ Λ : Finset Site, filling Λ n ψ ≤ (∫ X, ψ X) + ε := by
  let B := Metric.closedBall (0 : Point 2) (L+1)
  have hs : HasCompactSupport ψ := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 (L:ℝ)) fun X hX => by simpa using hψ.support X hX
  have hu := hs.uniformContinuous_of_continuous hc
  have hV : 0 ≤ volume.real B := measureReal_nonneg
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp hu (ε/(volume.real B+1)) (by positivity)
  have hn : Tendsto unit atTop (𝓝 0) := by
    have := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    exact this
  filter_upwards [hn.eventually (gt_mem_nhds (lt_min hd one_pos))] with n hn Λ
  obtain ⟨h₁,h₂⟩ := filling_le (n := n) (Λ := Λ) hψ
  have hψi : Integrable ψ := hc.integrable_of_hasCompactSupport hs
  have hsn (X : Point 2) : ‖point n (index n X)-X‖ < min δ 1 := (snap n X).trans_lt hn
  refine h₂.trans ?_
  have hz : ∀ X ∉ B, ψ (point n (index n X)) - ψ X = 0 := by
    intro X hX
    have hX' : (L:ℝ)+1 < ‖X‖ := by simpa [B] using hX
    have h₃ := (hsn X).trans_le (min_le_right _ _)
    have h₄ : (L:ℝ) < ‖point n (index n X)‖ := by
      have := norm_sub_norm_le X (point n (index n X))
      rw [norm_sub_rev] at this
      linarith only [this,h₃,hX']
    rw [not_not.mp fun h0 => h₄.not_ge (hψ.support _ h0),
      not_not.mp fun h0 => (hX'.trans' (by linarith only)).not_ge (hψ.support X h0),sub_zero]
  have hd' : ∫ X, (ψ (point n (index n X)) - ψ X) ≤ ε := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := B) hz]
    refine (setIntegral_mono_on (h₁.sub hψi).integrableOn (integrableOn_const (C := ε/(volume.real B+1))
      (measure_closedBall_lt_top.ne)) measurableSet_closedBall fun X _ => ?_).trans ?_
    · have := hδ (a := point n (index n X)) (b := X) (by rw [dist_eq_norm]; exact (hsn X).trans_le (min_le_left _ _))
      exact ((le_abs_self _).trans_lt this).le
    · rw [setIntegral_const,smul_eq_mul,mul_div_assoc',div_le_iff₀ (by positivity)]
      nlinarith only [hV,he]
  rw [integral_sub h₁ hψi] at hd'
  linarith only [hd']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
