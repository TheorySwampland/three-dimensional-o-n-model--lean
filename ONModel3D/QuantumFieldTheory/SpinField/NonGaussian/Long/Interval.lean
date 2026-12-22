module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Resample

/-! Long intervals in the common height experiment. All factors refer to the same completed word, auxiliary table and terminal window. The threshold on earlier intervals counts selected intervals, independently of the gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Filter MeasureTheory Threshold Budget Height.Crossing Height.Experiment
open Critical (Spacing)
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {K η τ δ c : ℝ} {D L k₀ k J N I V : ℕ} {l : List Segment}

def cost (ν : ProbabilityMeasure (SpinConfiguration 2)) (τ : ℝ) (k : ℕ) (s : Segment) :=
  (2:ℝ)^(τ*k) * Real.sqrt (boxSum ν (2^s.u) / boxSum ν (2^s.v))

theorem cost_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (τ : ℝ)
    {s : Segment} (hs : s.u+k = s.v) :
    cost ν τ k s = (2:ℝ)^(τ*k) * rootMass (boxSum ν) s.v k := by
  rw [cost,rootMass,show s.v-k = s.u by omega]

def Bound (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : ℝ) (D L k₀ : ℕ)
    (η τ δ : ℝ) (J k I V : ℕ) :=
  ∀ᶠ N : ℕ in atTop, IsRecord (dyadicLog (boxSum ν)) (5/6) N →
    ∀ l : List Segment, Admissible (dyadicLog (boxSum ν)) η k₀ k J N l →
      ∀ᶠ Λ : Finset Site in atTop, ∀ a : ↥Λ, a.val = -pole D (2^N) →
        let H := retained law a L (2^N) (1-τ/2) K 3 δ k₀ k l
        ∀ i : ℕ, ∀ hi : i < l.length, I ≤ i → V ≤ l[i].v → l[i].long = true →
          H (i+1) ≤ ENNReal.ofReal (cost ν τ k l[i]) * H i

def Retention (ν : ProbabilityMeasure (SpinConfiguration 2)) (K : ℝ) :=
  ∀ (D L : ℕ), K+2 ≤ D → 2*D ≤ L →
    ∀ᶠ k₀ : ℕ in atTop, ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ τ : ℝ in 𝓝[>] 0,
      ∃ (δ : ℝ) (J : ℕ), 0 ≤ δ ∧ δ + 1/(k₀:ℝ)^2 ≤ 1/1000000 ∧
        ∀ᶠ k : ℕ in atTop, ∃ I V : ℕ, Bound ν K D L k₀ η τ δ J k I V

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
