module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict.Truncate
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Positivity

/-! The finite detector covariance converges to a sum of stationary
connected pairings. The same spatial estimate bounds each limiting
summand before summing over low columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project cubes)
open Meet.Reading.Orbit (step source)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Spatial (clipped)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows follows_expand)
open Chain.Scale.Report.Gain
open scoped Classical Topology
open NonGaussian Real
open Meet.Restart.Layer (translate)
open Chain.Scale.Report.Gain.Interior (Interval pairing shell outside)
open Chain.Scale.Report.Gain.Carrier (canon Decays layer_size)
open Chain.Scale.Report.Gain.Carrier.Feedback (cutoff layer_norm)
open StatisticalMechanics (moveIndex)
open scoped RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {m N : ℕ} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    {p : Letters A} {κ : ℝ} (hκ : 0 < κ) (hp : Lower p κ) (f : Word A N → ℝ)
    {σ : Type*} {l : Filter σ} {S : σ → ℕ} {q : σ → ℕ → Letters A}
    (hq : ∀ t j, Lower (q t j) κ)
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η η' ω C ε d D : ℝ} {j k : ℕ}
    (hh : ∀ t, Homogeneous (q t j)) (hp' : Homogeneous p) (hs : ∀ t, N ≤ S t)

def reading (hk : K.push p = p) (hh : Homogeneous p) (f : Word A N → ℝ) (j : ℕ)
    (V : Hilbert p) : ℝ :=
  ∑' u, ⟪stationary hk f j,translate hh u V⟫

include hp hh in
theorem Screened.read [l.NeBot] (h : Screened ν η C ω) (hC : 0 ≤ C) (hω : 0 < ω)
    (h' : Uniform ν η') (hε : ε ≤ η) (hε' : ε ≤ η') (hk : K.push p = p)
    (hf : ∀ x, |f x| ≤ 1) (ht : Tendsto S l atTop)
    (hw : ∀ i, Words l (fun t => q t i) p) (ha : Along l ν hc κ ε q)
    (hd : 0 < d) (hD : 0 ≤ D) (hr : 1 ≤ k) {V : ∀ t, Hilbert (q t j)} {W : Hilbert p}
    (hb : ∀ᶠ t in l, Decays (q t j) (2*k) d D (canon (positive (hq t j) hκ) (V t)))
    (hv : Follows l (fun t => q t j) p V W) :
    Tendsto (fun t => scalar hc hκ (hq t) (hs t) f j
      (canon (positive (hq t j) hκ) (V t))) l (𝓝 (reading hk hp' f j W)) ∧
      ∀ u, |⟪stationary hk f j,translate hp' u W⟫| ≤ price C ω d N j m u * D := by
  let R (t) := Tree.combine (S t) m
  let Z (t) := defect hc hκ (hq t) (hs t) f j
  let Y (t) := term (hh t) (R t) (Z t) (canon (positive (hq t j) hκ) (V t))
  have hR : Tendsto R l atTop :=
    tendsto_atTop_mono (fun t => Tree.le_combine (S t) m) ht
  have he (u : Site) : Tendsto (fun t => Y t u) l (𝓝 ⟪stationary hk f j,translate hp' u W⟫) :=
    term_limit (fun t => positive (hq t j) hκ) hh hp' hd hr hR (hw j) hb hv
      (h'.defect_follows hc hκ f hq hε' hk hp hf hs ht hw ha j) u
  have hy : ∀ᶠ t in l, ∀ u, ‖Y t u‖ ≤ price C ω d N j m u * D := by
    filter_upwards [hb,ha j] with t ht h₁ u
    obtain ⟨_,_,_,_,_,_,hj,I⟩ := h₁
    rw [Real.norm_eq_abs]
    unfold Y term
    split_ifs with hu
    · exact h.cutoff_bound hc hκ (hq t) (hs t) hC hω hd hr I hε hj (hh t) hf hu ht
    · rw [abs_zero]
      exact mul_nonneg (price_nonneg hC) hD
  refine ⟨?_,fun u => ?_⟩
  · have ht' := tendsto_tsum_of_dominated_convergence
      ((price_sum hω hd C N j m).mul_right D) he hy
    refine ht'.congr fun t => ?_
    change (∑' u, Y t u) = pairing hc (positive (hq t j) hκ) (S t)
      (clipped hc hκ (hq t) (hs t) f j) (Carrier.energy _ (Tree.combine (S t) m))
    rw [defect_pair,energy_sum (hh t)]
  · rw [← Real.norm_eq_abs]
    exact le_of_tendsto (he u).norm (hy.mono fun _ h => h u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Predict
end
