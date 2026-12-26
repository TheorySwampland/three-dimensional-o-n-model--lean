module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Continuity

/-! The pointwise formula for the angular derivative holds almost everywhere for the product measure. The uniform Lipschitz bound controls its absolute value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

abbrev quarter : Measure ℝ := volume.restrict (Set.Ioc (0:ℝ) (π/2))

theorem ae_interior : ∀ᵐ θ ∂quarter, θ ∈ Set.Ioo (0:ℝ) (π/2) := by
  rw [quarter, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact ae_restrict_mem measurableSet_Ioo

theorem ae_angle : ∀ᵐ θ ∂quarter, θ ∈ Set.Icc (0:ℝ) (π/2) :=
  ae_interior.mono fun _ h => Set.Ioo_subset_Icc_self h

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (t : E → ℝ) {s K : ℝ} {ν : Measure (Snapshot N V E)} [IsFiniteMeasure ν]

theorem ae_deriv (hs : 0 < s) (hν : ν ≪ G.snap s) (hg : ∀ᵐ x ∂ν, Good G s K x) :
    ∀ᵐ p ∂quarter.prod ν, HasDerivAt (fun φ => G.gain t s (snapshot G φ p.2))
      (-total G t s p.1 p.2) p.1 := by
  filter_upwards [ae_amp_prod G hν quarter, Measure.quasiMeasurePreserving_fst.ae ae_angle,
    Measure.quasiMeasurePreserving_snd.ae hg] with p ha hθ hx
  refine Rotation.deriv_gain G t hs p.2 p.1 ha fun i => ?_
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) ((hx p.1 hθ).2 i).1

theorem integrable (hs : 0 < s) (hν : ν ≪ G.snap s) (hg : ∀ᵐ x ∂ν, Good G s K x) :
    Integrable (Function.uncurry (total G t s))
      ((volume.restrict (Set.Ioc (0:ℝ) (π/2))).prod ν) := by
  obtain ⟨L,hL⟩ := uniform_lipschitz G t hs K
  refine Integrable.of_bound (measurable_total G t hs).aestronglyMeasurable (L : ℝ) ?_
  filter_upwards [ae_deriv G t hs hν hg, Measure.quasiMeasurePreserving_fst.ae ae_interior,
    Measure.quasiMeasurePreserving_snd.ae hg] with p hd hθ hx
  have h : Set.Icc (0:ℝ) (π/2) ∈ 𝓝 p.1 := Icc_mem_nhds hθ.1 hθ.2
  have he := norm_deriv_le_of_lipschitzOn h (hL p.2 hx)
  rw [hd.deriv, norm_neg] at he
  exact he

theorem intervalIntegrable (hs : 0 < s) (hν : ν ≪ G.snap s)
    (hg : ∀ᵐ x ∂ν, Good G s K x) :
    IntervalIntegrable (fun θ => ∫ x, total G t s θ x ∂ν) volume 0 (π/2) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le pi_div_two_pos.le).mpr
    (integrable G t hs hν hg).integral_prod_left

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end
