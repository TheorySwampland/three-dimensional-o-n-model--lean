module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross.Groups

/-! Restoring the last short pieces of the sides, along a sequence of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Cross
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical NonGaussian Construction Construction.WallGate Filter MeasureTheory
open scoped Topology

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

open Stress.Fixed.Shell.Slide (Arm coord)

variable {n r : ℕ → ℕ} {X : ℕ → Observable} {L M : ℕ} {d ε : ℝ}

theorem trial_prediction (ht : Trial θ μ n r X) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, prediction (θ j) (X j) (scale (n j)) ≤ C := by
  obtain ⟨C, hC⟩ := ht.bounded 256 (by decide)
  exact ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hC.mono fun _ h => h.trans (le_max_right _ _)⟩

theorem product_small (hν : ∀ j, Row (θ j) (μ j)) (hb : Current.BoundedTwist)
    (ht : Trial θ μ n r X) (hL : 256 ≤ L)
    (g : ℕ → Arm → Observable) (hg : ∀ j i, Continuous (g j i))
    (hs : ∀ j i, DependsOn (g j i) (output (n j / 2) (n j / L) i : Set Site))
    (hbg : ∀ j i σ, |g j i σ| ≤ 1) (he : 0 < ε) :
    ∀ᶠ j in atTop, |∫ σ, prepared (θ j) (n j) (X j) σ * ∏ i, g j i σ
      ∂(volumeLaw (θ j) (volume (n j / 2) (n j / L)) 0 (exterior 0)).toMeasure| ≤ ε := by
  obtain ⟨C, hC, hc⟩ := trial_prediction ht
  have hL₀ : 0 < L := by omega
  have hl : 0 < (L : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hL₀)
  let δ := ε / 2 / C
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨M, hM, hm⟩ := ((eventually_ge_atTop (16*L)).and
    (Delete.eventual hb hl 108 hδ)).exists
  have hs₀ := group_small hν hb ht hL hM g hg hs hbg (half_pos he)
  filter_upwards [hc, trial_size ht, hs₀, ht.large.eventually hm,
    ht.large.eventually (frame_eventually hL),
    ht.large.eventually (thin_eventually hL hM)] with j hj hr hu ha hf hp
  obtain ⟨m, hm, hsmall⟩ := ((eventually_ge_atTop (n j)).and hu).exists
  obtain ⟨hv, hw⟩ := hp
  let H (σ : SpinConfiguration 2) := ∏ i, g j i σ
  have hH : Continuous H := continuous_finsetProd _ fun i _ => hg j i
  have hdep : DependsOn H (unionOf (output (n j / 2) (n j / L)) : Set Site) :=
    fun ⦃_ _⦄ hh => Finset.prod_congr rfl fun i _ => hs j i
      fun _ hi => hh _ (mem_unionOf.mpr ⟨i, hi⟩)
  have hbound (σ) : |H σ| ≤ 1 := by
    rw [show H σ = _ from (rfl : H σ = ∏ i, g j i σ), Finset.abs_prod]
    simpa only [Finset.prod_const_one] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => abs_nonneg _)
        (fun i _ => hbg j i σ))
  have hw₀ : 1 ≤ n j / L := by omega
  have hh := ratio_length hL₀ hw₀
  have hloc := (ht.support j).mono (Finset.coe_subset.mpr
    (Cut.box_subset (show r j ≤ scale (n j) - 1 by have := hr.1; omega)))
  obtain ⟨hx, hx'⟩ := Frame.prepared_local (β := θ j) hf (ht.continuous j) hloc
  have h₀ := root_estimate hf hm (Slide.origin m) hv hw hh (ha
      (θ j) inferInstance) hx hx' hH hdep hbound
  rw [prepared_mass _ (ht.continuous j)] at h₀
  have h₁ := h₀.trans (mul_le_mul_of_nonneg_left hj hδ.le)
  rw [show δ * C = ε / 2 from div_mul_cancel₀ _ hC.ne'] at h₁
  have split {p q : ℝ} (h : |p| < ε / 2) (h' : |p-q| ≤ ε / 2) : |q| ≤ ε := by
    rw [abs_lt] at h
    rw [abs_le] at h' ⊢
    constructor <;> linarith
  exact split hsmall h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Cross
end
