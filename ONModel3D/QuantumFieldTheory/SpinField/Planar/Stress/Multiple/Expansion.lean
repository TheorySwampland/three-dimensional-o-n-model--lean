module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Result

/-! Finite radial expansion for every ordered derivative of the split
stress. All lists of a fixed length share an exponent set. The cutoff,
the initial width and the magnification remain explicit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ q r L : ℝ}

def jetState (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ) (A : Tensor)
    (I : List (Fin 3)) : Space G Δ :=
  limUnder (𝓝[>] 0) fun t => jet I (splitPacket G Δ B A t) 0

theorem jet_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor) (I : List (Fin 3)) :
    Tendsto (fun t => jet I (splitPacket (magneticExtension K) Δ B A t) 0)
      (𝓝[>] 0) (𝓝 (jetState (magneticExtension K) Δ B A I)) :=
  tendsto_nhds_limUnder ((split_family hν hS h B A).jet_limit I)

theorem probe_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor) (I : List (Fin 3))
    (hq : 0 < q) :
    Tendsto (probe (magneticExtension K) Δ B A I q)
      (𝓝[>] 0) (𝓝 (jetState (magneticExtension K) Δ B A I)) :=
  (jet_tendsto hν hS h B A I).comp (tendsto_width hq)

theorem jet_mode (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor) (I : List (Fin 3)) :
    Mode (magneticExtension K) Δ (3 + I.length) (jetState (magneticExtension K) Δ B A I) :=
  (split_family hν hS h B A).jet_mode I (jet_tendsto hν hS h B A I)

theorem jet_nil_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (A : Tensor) :
    jetState (magneticExtension K) Δ B A [] = Shear.stressState (magneticExtension K) Δ B A :=
  tendsto_nhds_unique (jet_tendsto hν hS h B A [])
    (splitPacket_tendsto (Shear.strong_of_scaling hν hS h A B))

theorem jet_expansion (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (n : ℕ) (hL : 0 < L) :
    ∃ s : Finset ℝ, 0 ∈ s ∧ (∀ d ∈ s, d ∈ Set.Ico 0 L) ∧
      ∀ (A : Tensor) (B : ℝ) (I : List (Fin 3)), I.length = n →
        ∀ {q r : ℝ}, 0 < q → 0 < r → q * r < 1 →
          ∃ (v : ℝ → Space (magneticExtension K) Δ) (C : ℝ),
            (∀ d, Mode (magneticExtension K) Δ (3 + n + d) (v d)) ∧
            ∀ t : ℝ, 0 < t → t ≤ r →
              ‖probe (magneticExtension K) Δ B A I q t - ∑ d ∈ s, t ^ d • v d‖ ≤ t ^ L * C := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun n l p _ => congrFun (magneticExtension_spin K n l) p) hc
  obtain ⟨s,h₀,hs,he⟩ := strict_powers hc hb (3+n) hL (by positivity)
    (Fixed.Construction.Visible.Volume.finite hν hS h ht _)
  refine ⟨s,h₀,hs,?_⟩
  intro A B I hI q r hq hr hqr
  subst n
  exact he (probe_propagates hν hS h B A I hq hr hqr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
