module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing.Section
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! Integral form of the quarter-turn identity in centerstep/move.md (3). Absolute continuity is required only for the sample law relative to the reference law. The angle curves are Lipschitz. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing

open Finset MeasureTheory Real
open Four.Stream (Graph Base World Snapshot Center Index now)
open Rotation (turn snapshot rate)
open LeeYang (prior)
open Leaf (Side corner)
open scoped ENNReal NNReal ComplexConjugate Topology

variable {N : ℕ+} {V E : Type} (G : Graph N V E)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

variable (t : E → ℝ) {s K : ℝ} {ν : Measure (Snapshot N V E)} [IsFiniteMeasure ν]

theorem ae_integral (hs : 0 < s) (hν : ν ≪ G.snap s)
    (hg : ∀ᵐ x ∂ν, Good G s K x) :
    ∀ᵐ x ∂ν, G.gain t s x - G.gain t s (snapshot G (π/2) x) =
      ∫ θ, total G t s θ x ∂quarter := by
  have hd := Measure.measurePreserving_swap.quasiMeasurePreserving.ae (ae_deriv G t hs hν hg)
  obtain ⟨L,hL⟩ := uniform_lipschitz G t hs K
  filter_upwards [hg,Measure.ae_ae_of_ae_prod hd] with x hx hx'
  let f (θ : ℝ) := G.gain t s (snapshot G θ x)
  have hl : LipschitzOnWith L f (Set.uIcc 0 (π/2)) := by
    rw [Set.uIcc_of_le pi_div_two_pos.le]
    exact hL x hx
  have he : (∫ θ, deriv f θ ∂quarter) = ∫ θ, -total G t s θ x ∂quarter :=
    integral_congr_ae (hx'.mono fun _ h => h.deriv)
  have hi := hl.absolutelyContinuousOnInterval.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le pi_div_two_pos.le, he, integral_neg] at hi
  unfold f at hi
  rw [Rotation.snapshot_zero] at hi
  exact (neg_inj.mp (by rw [neg_sub,hi]))

theorem integral (hs : 0 < s) (hν : ν ≪ G.snap s) (hg : ∀ᵐ x ∂ν, Good G s K x) :
    (∫ x, G.gain t s x - G.gain t s (snapshot G (π/2) x) ∂ν) =
      ∫ θ in (0:ℝ)..π/2, ∫ x, total G t s θ x ∂ν := by
  rw [intervalIntegral.integral_of_le pi_div_two_pos.le,
    integral_integral_swap (integrable G t hs hν hg)]
  exact integral_congr_ae (ae_integral G t hs hν hg)

theorem integral_le (hs : 0 < s) (hν : ν ≪ G.snap s) (hg : ∀ᵐ x ∂ν, Good G s K x)
    {C : ℝ} (hc : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), (∫ x, total G t s θ x ∂ν) ≤ C) :
    (∫ x, G.gain t s x - G.gain t s (snapshot G (π/2) x) ∂ν) ≤ C * (π/2) := by
  rw [integral G t hs hν hg]
  refine (intervalIntegral.integral_mono_on pi_div_two_pos.le
    (intervalIntegrable G t hs hν hg) intervalIntegrable_const hc).trans_eq ?_
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]

theorem mean_le (hs : 0 < s) (hν : ν ≪ G.snap s) (hg : ∀ᵐ x ∂ν, Good G s K x)
    {C : ℝ} (hc : ∀ θ ∈ Set.Icc (0:ℝ) (π/2), (∫ x, total G t s θ x ∂ν) ≤ C) :
    (∫ x, G.gain t s x ∂ν) - (∫ x, G.gain t s (snapshot G (π/2) x) ∂ν) ≤ C * (π/2) := by
  have h₀ : Integrable (G.gain t s) ν := by
    simpa only [Rotation.snapshot_zero] using
      integrable_gain G t hs hg (Set.left_mem_Icc.mpr pi_div_two_pos.le)
  have h₁ := integrable_gain G t hs hg (Set.right_mem_Icc.mpr pi_div_two_pos.le)
  rw [← integral_sub h₀ h₁]
  exact integral_le G t hs hν hg hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Swing
end
