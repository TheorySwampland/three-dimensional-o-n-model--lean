module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Lag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Mirror.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! The local spectral test concerns one observable and one magnetic
limit. No identification of the whole physical space with its magnetic
subspace is used for propagation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Critical Filter MeasureTheory NonGaussian Real Stress.Fixed
open Equator.Peak.Wall (Table Template terminal)
open Selection.Observation.Estimate.Discrete (Raw signal)
open scoped Topology

variable {b : ℝ → ℝ}

/-- Extract the profile of a true peak, using the same vector at
every fixed radius and the gap of the limiting physical spectrum at
four. The gap is only used on the indicated spectral measure. -/
def Profile (μ : ProbabilityMeasure (SpinConfiguration 2)) (T : Template b)
    (Y : ℝ → FieldLaw 2) (Q : FieldLaw 2) (t₀ η γ : ℝ) : Prop :=
  ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
    (∀ i, exponential b t₀ η (s i) ≤ 2 * b (s i)) →
    (∀ i, error γ (s i) ≤ b (s i)) →
    Tendsto (Y ∘ s) atTop (𝓝 Q) →
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (ρ : Measure ℝ) (f : ℝ → ℝ), IsFiniteMeasure ρ ∧
      (∀ z, Integrable (fun D => exp (-(2*z)*D)) ρ ∧
        (∫ D, exp (-(2*z)*D) ∂ρ) = f z ^ 2) ∧
      (∀ z : ℝ, Tendsto (fun i =>
        Shell.mirror μ (T.X (s (k i))) (terminal (s (k i)+z)) / b (s (k i))) atTop (𝓝 (f z))) ∧
      ∀ᵐ D ∂ρ, |4-D| ≤ η → D = 4

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {Y : ℝ → FieldLaw 2} {Q : FieldLaw 2}
    {V : ℝ → Raw} {T : Template (signal V)} {α κ ξ t₀ K γ η : ℝ}
    (h : Table V T α κ ξ t₀ K) (hμ : IsFreeBoundaryState betaChi μ)
    (hγ : 0 < γ) (hγξ : γ < ξ) (hη : η ∈ Set.Ioc (0:ℝ) 1)

include h hμ hγ hγξ hη

theorem persistent_of_lower
    (hl : ∀ s : ℕ → ℝ, Tendsto s atTop atTop →
      (∀ i, exponential (signal V) t₀ η (s i) ≤ 2 * signal V (s i)) →
      (∀ i, error γ (s i) ≤ signal V (s i)) →
      Tendsto (Y ∘ s) atTop (𝓝 Q) → ∀ q, ∃ᶠ i in atTop, Mirror.Lower μ T s q i) :
    ∃ c > (0:ℝ), Persistent Y Q (signal V) t₀ η γ c := by
  obtain ⟨c,hc,hh⟩ := Mirror.lag_frequently h hμ Current.bounded_twist hγ hγξ
  exact ⟨c,hc,fun s hs hp he hy q => hh η hη.1 hη.2 s hs hp he q (hl s hs hp he hy q)⟩

theorem Profile.persistent (hr : Profile μ T Y Q t₀ η γ) :
    ∃ c > (0:ℝ), Persistent Y Q (signal V) t₀ η γ c := by
  obtain ⟨c,hc,hh⟩ := Mirror.lag h hμ Current.bounded_twist hγ hγξ
  refine ⟨c,hc,?_⟩
  intro s hs hp he hy q
  obtain ⟨k,hk,ρ,f,hρ,hσ,hf,hgap⟩ := hr s hs hp he hy
  have hs' : Tendsto (s ∘ k) atTop atTop := hs.comp hk.tendsto_atTop
  have hm := (Mirror.profile_four h hμ Current.bounded_twist hγ hγξ hη hs'
    (fun i => hp (k i)) (fun i => he (k i)) hρ hσ hf hgap).2.2 (q+log 16)
  exact hk.tendsto_atTop.frequently
    ((hh η hη.1 hη.2 (s ∘ k) hs' (fun i => hp (k i)) (fun i => he (k i)) q hm).frequently)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
