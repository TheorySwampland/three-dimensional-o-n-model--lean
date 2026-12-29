module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # The terminal reflection tests on the probe trajectory

The fixed fields are taken from the law of the original scalar probe.
Their correction is read at the original spacing and in the same
normalization as the divergence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error spacing Envelope)
open Set MeasureTheory Real Curvature Orbit
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ ν₀ K : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {O : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}

/-- The actual wall criterion. The microscopic support and stress change
bounds are supplied by the common table. The three remaining checks
use one, three and one mirror readings, respectively. -/
theorem Table.probe (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hS : IsRawField S) (hp : p ≠ 0)
    (hO : ∀ P ∈ Equator.fixed (clusterLaws μ S p) (timeAct p), O ∈ 𝓝 P)
    (A : Chart (law μ S (probeUnit μ S p) ∘ spacing) (Equator.fixed (clusterLaws μ S p) (timeAct p)) O m)
    (hβ : A.β < ξ) (w : Cutoff) (h₀ : 0 < ν₀)
    (hf : ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      ∀ P ∈ Equator.fixed (clusterLaws μ S p) (timeAct p),
        Tendsto ((law μ S (probeUnit μ S p) ∘ spacing) ∘ t) atTop (𝓝 P) →
        Tendsto (fun i => Shell.mirror μ (T.X (t i)) (terminal (t i))) atTop (𝓝 0))
    (hb : Balanced μ T (law μ S (probeUnit μ S p) ∘ spacing)
      (Equator.fixed (clusterLaws μ S p) (timeAct p)) t₀ A.β)
    (M : Exchange.Motion A w (h.stationary hμ Current.bounded_twist hf) (probe_shift hμ hS hp) h₀)
    (hm :
      let E := A.correction w (h.stationary hμ Current.bounded_twist hf) (probe_shift hμ hS hp) h₀
      ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
      Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
      ∀ P ∈ Equator.fixed (clusterLaws μ S p) (timeAct p), Tendsto (fun i => law μ S (probeUnit μ S p) (spacing (x i).j)) atTop (𝓝 P) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
        9 * B ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
        (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun i => M.identity.quotient (x (k i)) t s)
          atTop (𝓝 (response I d s))) ∧
        ∀ ε > 0, ∀ᶠ i in atTop, Shell.mirror μ (T.X (x (k i)).j) (terminal (x (k i)).j) ≤
          (B + ε) * Sample.size E (x (k i))) :
    ∃ U : Set (FieldLaw 2), IsOpen U ∧ Equator.fixed (clusterLaws μ S p) (timeAct p) ⊆ U ∧ U ⊆ O ∧
      Nondecreasing (law μ S (probeUnit μ S p) ∘ spacing) (Equator.fixed (clusterLaws μ S p) (timeAct p)) U m ∧
      (clusterLaws μ S p ⊆ Equator.fixed (clusterLaws μ S p) (timeAct p) →
        ∀ η ℓ : ℝ, 0 < η → 0 < ℓ → Envelope (exponential (signal V) t₀ η) ℓ) := by
  obtain ⟨d⟩ := field_gauge (Law.fixed_compact hμ hS hp)
  obtain ⟨U,hu,hf',ho,E',_,_,_,_,_,hs⟩ := h.visit hμ Current.bounded_twist d
    (probe_trajectory hμ hS hp) hO M.identity hβ hb hm
  refine ⟨U,hu,hf',ho,hs.increment.nondecreasing,fun hk _ _ hη hℓ => ?_⟩
  exact hs.increment.envelope ((probe_trajectory hμ hS hp).eventually_mem
    (fun _ hP => hu.mem_nhds (hf' (hk hP)))) hη hℓ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
