module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Sheet.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Countable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Gain
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A full-dimensional stationary sheet forces selection at the given
cluster law under the actual one-step detection and local window bounds.
Only a stationary law and a detector identity on real arcs are needed
on the reference side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection

open Critical NonGaussian Filter MeasureTheory Reference Residue.Sheet
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {f : RealTest}
    {Q : FieldLaw 2} {H : ℝ → ℝ} {β s₀ ℓ : ℝ}

/-- No information on a step leaving the neighborhood is required.
After fast steps have been excluded on all visits the zero potential
satisfies the local gain condition. -/
theorem select_of_slow_visit
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f) (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S f i ∘ Speed.spacing))
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S f) (Speed.mesh s₀ ℓ (σ j))) Q →
      ∀ᶠ i in map σ atTop, Speed.cost H β s₀ ℓ i < 2 * Speed.error β (Speed.time s₀ ℓ i)) :
    HasFieldLimit atBot (law ν S (probeUnit ν S f)) Q ∧ clusterLaws ν S f = {Q} ∧
      ∃ t₁, IntegrableOn H (Set.Ioi t₁) := by
  let a := Speed.mesh s₀ ℓ
  let l := atTop ⊓ comap (fun i => law ν S (probeUnit ν S f) (a i)) (𝓝 Q)
  have ha : Vanishing a := Speed.vanishing_mesh s₀ hℓ
  have : l.IsCountablyGenerated := probe_visit_countablyGenerated hν hS hf ha Q
  have hu : ∀ᶠ i in l, Speed.cost H β s₀ ℓ i < 2 * Speed.error β (Speed.time s₀ ℓ i) := by
    refine eventually_iff_seq_eventually.mpr fun σ hσ => ?_
    obtain ⟨h₁, h₂⟩ := (tendsto_probe_visit_iff hν hS hf ha).mp hσ
    exact eventually_map.mp (hvis σ h₁ h₂)
  apply select_of_gain hν hS hf hQ hs hℓ hβ hH hv (U := fun _ => 0) zero_lt_one
    zero_lt_one zero_lt_one le_rfl
  filter_upwards [hu] with i hi
  have hn := Real.rpow_nonneg (hH.cost_nonneg β s₀ i) (1 + (1:ℝ))
  exact ⟨fun he => (hi.not_ge he).elim, by simpa only [abs_zero, one_mul] using hn,
    by simpa only [abs_zero, one_mul] using hn⟩

variable {A ι Y : Type*} [Fintype ι] [Fintype A] [Nonempty A] [MeasurableSpace A]
    [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] [NormedAddCommGroup Y]
    {b : ℕ} {K : Channel b A} {X : Detector A (ι → ℝ)} {h : (ι → ℝ) → Y}
    {U : (ι → ℝ) → Reader A} {G : (ι → ℝ) → Source} {p : (ι → ℝ) → Table A}

theorem select_of_stationary_sheet
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f) (hs : 0 ≤ s₀) (hℓ : 0 < ℓ) (hβ : 0 < β)
    (hH : Speed.Envelope H ℓ)
    (hv : ∀ i, Speed.Bound H β (measurement ν S f i ∘ Speed.spacing))
    (h0 : ∀ᶠ z in 𝓝 0, h z = 0)
    (hp : Along h id 0 (fun z => Admits K (U z) (G z) (p z)))
    (ha : ∀ a, AnalyticAt ℝ (fun z => p z X.sites a) 0)
    (hx : Vanishes h (fun _ : Unit => X.defect p))
    (hvis : ∀ σ : ℕ → ℕ, Tendsto σ atTop atTop →
      HasFieldLimit atTop (fun j => law ν S (probeUnit ν S f) (Speed.mesh s₀ ℓ (σ j))) Q →
      ∃ q, Trial (map σ atTop) (Speed.cost H β s₀ ℓ) (Speed.error β ∘ Speed.time s₀ ℓ)
        K X p q) :
    HasFieldLimit atBot (law ν S (probeUnit ν S f)) Q ∧ clusterLaws ν S f = {Q} ∧
      ∃ t₁, IntegrableOn H (Set.Ioi t₁) := by
  obtain ⟨R⟩ := select_flat h0 hp ha hx
  apply select_of_slow_visit hν hS hf hQ hs hℓ hβ hH hv
  intro σ hσ hq
  obtain ⟨q, ht⟩ := hvis σ hσ hq
  exact ht.slow R h0 ((hH.tendsto_cost s₀ hℓ hβ).mono_left hσ)
    (Eventually.of_forall fun i => add_pos_of_nonneg_of_pos (hH.nonneg _) (Speed.error_pos _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection
