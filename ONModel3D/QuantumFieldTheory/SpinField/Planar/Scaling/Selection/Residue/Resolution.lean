module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Resolution.Drift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
import Mathlib.Tactic.Positivity

/-! Selection from actual coefficient data and a compact real resolution.
The fixed chart is independent of the resolution box, the subsequence
of visits and the stationary law chosen at the start of each path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory UniqueCFT.Rigidity Selection.Residue
open scoped Topology

variable {X : Type} {κ E U V M : Type*} {ι : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {s₀ ℓ β : ℝ} {G : X → X →L[ℝ] X →L[ℝ] ℝ}
    {F : ReferenceData X E V U T} {h : X → M} {C : Reference.Cover κ ι h}
    {x : ℕ → E} {L : ℝ}

theorem HasChart.of_resolution (B Λ : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] (D : Resolution C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S p i ∘ Speed.spacing))
    (hZ : AnalyticAt ℝ F.Z 0) (hg : Relative G F.f) (hf : AnalyticAt ℝ F.f 0)
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E)
    (hL : 0 < L) (hl : ∀ᶠ z in 𝓝 0, ‖h z‖ ≤ L * ‖F.f z‖ ∧ ‖F.f z‖ ≤ L * ‖h z‖)
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S p) (Speed.mesh s₀ ℓ (σ j))) Q →
      Nonempty (Actual F h (map σ atTop) x (Speed.cost H β s₀ ℓ)
        (Speed.error β ∘ Speed.time s₀ ℓ) D.degree B Λ)) :
    HasChart ν S p Q := by
  let a := Speed.mesh s₀ ℓ
  let l := atTop ⊓ comap (fun i => law ν S (probeUnit ν S p) (a i)) (𝓝 Q)
  have ha : Vanishing a := Speed.vanishing_mesh s₀ hℓ
  have : l.IsCountablyGenerated := probe_visit_countablyGenerated hν hS hp ha Q
  have hl' : l ≤ atTop := inf_le_left
  have hw : ∀ n, 0 < Speed.cost H β s₀ ℓ n :=
    fun _ => add_pos_of_nonneg_of_pos (hH.nonneg _) (Speed.error_pos _ _)
  have hex : ∃ ξ : ℕ → X, ∃ c > (0 : ℝ), ∃ b ≥ (0 : ℝ),
      Drift l ξ (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ) F.f c b := by
    by_cases hn : l.NeBot
    · obtain ⟨ψ, hh⟩ := D.drift B Λ (x := x) (ε := Speed.error β ∘ Speed.time s₀ ℓ)
        hZ hf hg.vanishes hdim hL hl ((hH.tendsto_cost s₀ hℓ hβ).mono_left hl') hw
        ((hH.next_cost s₀ hℓ hβ).mono hl') (fun σ hσ => by
          obtain ⟨h₁, h₂⟩ := (tendsto_probe_visit_iff hν hS hp ha).mp hσ
          exact hvis σ h₁ h₂)
      exact ⟨ψ ∘ x, hh⟩
    exact ⟨fun _ => 0, drift_of_refinement fun _ hσ => (hn hσ.neBot).elim⟩
  obtain ⟨ξ, c, hc, b, _, hd⟩ := hex
  refine ⟨s₀, ℓ, β, H, hs, hℓ, hβ, hH, hv, X, inferInstance, inferInstance, inferInstance,
    G, F.f, ξ, hg, hf, ?_⟩
  intro σ hσ hq
  have ht : map σ atTop ≤ l := (tendsto_probe_visit_iff hν hS hp ha).mpr ⟨hσ, hq⟩
  refine ⟨c, hc, b, hd.near.mono_left ht, hd.cost.mono_left ht, hd.nonneg.filter_mono ht,
    hd.upper.filter_mono ht, hd.lower.filter_mono ht, ?_⟩
  intro η hη
  obtain ⟨K, hK⟩ := hd.error η hη
  exact ⟨K, hK.filter_mono ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
