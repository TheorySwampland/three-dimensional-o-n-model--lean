module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Step

/-! From a single local square estimate to global stationarity,
a common angular value, and finite square integral at every rate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator

open Filter Set
open scoped Topology

open MeasureTheory Selection.Speed

variable {X : Type*}

/-- The conclusions on the full cluster set, before any selection of a
single law. The square integral starts at the original initial time. -/
structure Global (K : Set X) (S : ℝ → X → X) (m : X → ℝ) (b : ℝ → ℝ) (t₀ : ℝ) : Prop where
  stationary : K = fixed K S
  constant : ∃ q : ℝ, ∀ P ∈ K, m P = q
  square : ∀ η : ℝ, 0 < η → IntegrableOn (fun t => exponential b t₀ η t ^ 2) (Ioi t₀)
  envelope : ∀ {η ℓ : ℝ}, 0 < η → 0 < ℓ → Envelope (exponential b t₀ η) ℓ

variable [TopologicalSpace X] {Y : ℝ → X} {K O : Set X} {S : ℝ → X → X}
  {m δ : X → ℝ} {M : ℕ → ℝ → ℝ} {T L e w : ℕ → ℝ} {D : ℝ}
  {b : ℝ → ℝ} {t₀ c A κ g : ℝ}
  {E : Peak.Correction Y (fixed K S) O m b t₀}

/-- A single local estimate suffices. The neighborhood is used first
on a trimmed crossing and only then on the whole late trajectory. -/
theorem AngularLimit.global_of_increment (h : AngularLimit Y K S m M)
    (hc : Trajectory Y K) (hi : Increment K S m δ) (ht : Window.Transport M T w D)
    (hr : Tendsto (fun i => L i - D * i) atTop atTop) (hs : Tables M T L e)
    (hf : equality K S δ ⊆ fixed K S) (hO : ∀ P ∈ fixed K S, O ∈ 𝓝 P)
    (he : Peak.Increment E c A) : Global K S m b t₀ := by
  obtain ⟨q, hq⟩ := h.constant hc hi ht hr hs hf hO he.nondecreasing
  have hfixed : K ⊆ fixed K S := fun P hP =>
    hf (hi.equality_of_constant hP (q := q) fun t => hq _ (hi.invariant P hP t))
  have htail := hc.eventually_mem (fun P hP => hO P (hfixed hP))
  refine ⟨Subset.antisymm hfixed (fun _ hP => hP.1), ⟨q, hq⟩, ?_,
    fun hη hℓ => he.envelope htail hη hℓ⟩
  intro η hη
  obtain ⟨T', hT'⟩ := (he.envelope htail hη zero_lt_one).square
  rcases le_total t₀ T' with hle | hle
  · have hcont := (continuous_exponential hη.le E.nonneg E.bound).pow 2
    rw [← Ioc_union_Ioi_eq_Ioi hle]
    exact IntegrableOn.union (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self) hT'
  · exact hT'.mono_set (Ioi_subset_Ioi hle)

/-- Use a linear radius with exponentially decaying loss. The only
input concerning the corrected step is the signed one-step estimate
and the width control in the same neighborhood. -/
theorem AngularLimit.global_of_step {C γ : ℝ} (h : AngularLimit Y K S m M)
    (hc : Trajectory Y K) (hi : Increment K S m δ) (ht : Window.Transport M T w D)
    (hγ : 0 < γ) (hs : ∀ᶠ k in atTop, ∀ u v : ℝ, T k ≤ u → u ≤ v →
      Window.Slope (M k) u v (Window.lossRate C γ k))
    (hf : equality K S δ ⊆ fixed K S) (hO : ∀ P ∈ fixed K S, O ∈ 𝓝 P)
    (he : Peak.Step E κ g) : Global K S m b t₀ :=
  h.global_of_increment hc hi ht (Window.radius_room D)
    ⟨Window.tendsto_radius ht.nonneg, Window.tendsto_loss_radius C D hγ, hs⟩ hf hO he.increment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator
