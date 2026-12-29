module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Midpoint

/-! # Unit-plane reduction along the original trajectory

Choose the three-height comparison constant before the common step rate.
In the moving-rate test every reflected reading on the original lattice
uses exactly the source, the amplitude and the sample of the quotient. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error)
open Set MeasureTheory Real Curvature
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β γ ν ν₀ K C : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)}
  {Z : Type*} [TopologicalSpace Z] {Y : ℝ → Z} {F O L : Set Z} {m : Z → ℝ}

variable {E : Correction Y F O m (signal V) t₀} {w : Cutoff}

/-- Simultaneously calibrate the width gain, the step gain and the
late visit. Only reciprocally displaced probes and the unit gradient
estimate enter this choice. -/
theorem Table.visit (h : Table V T α κ ξ t₀ K)
    (hμ : IsFreeBoundaryState betaChi μ) (hc : Current.BoundedTwist)
    (d : Gauge F) (hy : Trajectory Y L) (hO : ∀ P ∈ F, O ∈ 𝓝 P)
    (H : Identity E w γ) (hβ : E.β < ξ) (hp : Balanced μ T Y F t₀ E.β)
    (hm : ∀ x : ℕ → Sample, (∀ i, Sample.Valid E (x i)) →
      Tendsto (Sample.depth ∘ x) atTop atTop → Tendsto (Sample.ν ∘ x) atTop (𝓝 0) →
      ∀ P ∈ F, Tendsto (fun i => Y (x i).j) atTop (𝓝 P) →
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ (U B d : ℝ) (I : ℝ → ℝ),
        9 * B ^ 2 ≤ 18 * U ^ 2 ∧ Pairing I d U ∧
        (∀ t ∈ Ioc (0 : ℝ) 1, ∀ s > 0, Tendsto (fun i => H.quotient (x (k i)) t s)
          atTop (𝓝 (response I d s))) ∧
        ∀ ε > 0, ∀ᶠ i in atTop, Shell.mirror μ (T.X (x (k i)).j) (terminal (x (k i)).j) ≤
          (B + ε) * Sample.size E (x (k i))) :
    ∃ U : Set Z, IsOpen U ∧ F ⊆ U ∧ U ⊆ O ∧
      ∃ E' : Correction Y F U m (signal V) t₀, E'.G = E.G ∧ E'.β = E.β ∧ E'.ν ≤ E.ν ∧
        ∃ g A : ℝ, Step E' g A := by
  obtain ⟨g,hg₀,hw⟩ := h.width_of_balance hμ hc E.power hβ d hy hp
  obtain ⟨C,hC,hphys⟩ := h.physical hμ hc hβ (fraction_pos hg₀) hm
  have hl := hphys.stepLimit
  have hg := stepGain_pos (fraction_pos hg₀) hC
  obtain ⟨U₁, hu₁, hf₁, T₁, δ, hδ, hs⟩ := hl.uniform hg₀ hC d hy (tolerance_pos hg)
  let ν := min (min δ E.ν) 1
  have hν : 0 < ν := lt_min (lt_min hδ E.rate) one_pos
  have hν₀ : ν ≤ E.ν := (min_le_left _ _).trans (min_le_right _ _)
  have hν₁ : ν ≤ 1 := min_le_right _ _
  have hνδ : ν ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨U₂, hu₂, hf₂, T₂, hw'⟩ := hw _ ⟨hν,hν₁⟩
  obtain ⟨T₃, he⟩ := eventually_atTop.mp (eventually_slow E.power (hβ.trans h.unit) hν)
  let U := interior O ∩ U₁ ∩ U₂
  have hup : U ⊆ O := fun _ hu => interior_subset hu.1.1
  have hfp : F ⊆ U := fun P hP =>
    ⟨⟨mem_interior_iff_mem_nhds.mpr (hO _ hP), hf₁ hP⟩, hf₂ hP⟩
  let T := max (max 0 E.T) (max T₁ (max T₂ T₃))
  let D := max 0 (max E.D T₁)
  have ht : E.T ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hd : E.D ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have ht₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have ht₂ : T₂ ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht₃ : T₃ ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ht₀ : 0 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hd₀ : 0 ≤ D := le_max_left _ _
  have hd₁ : T₁ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨U, (isOpen_interior.inter hu₁).inter hu₂, hfp, hup, E.restrict hup hν ht hd,
    rfl, rfl, hν₀, g, stepGain (fraction g) C, hg₀, hg, hν₁, hd₀, fun L hL => he L (ht₃.trans hL),
    fun L R hL hu => hw' L R (ht₂.trans hL) (fun s hmem => (hu s hmem).2), ?_⟩
  intro L R hL hu j hj hj'
  have hsl : L ≤ j := sub_nonneg.mp (hd₀.trans hj)
  have hsr : (j : ℝ) ≤ R := by
    have h' := sub_nonneg.mp (hd₀.trans hj')
    exact (Nat.cast_le.mpr (Nat.le_succ j)).trans h'
  exact hs ⟨ν, L, R, j⟩ ⟨⟨hν, hν₀⟩, hν₁, ht₀.trans hL, ht.trans hL,
    fun s hmem => hup (hu s hmem)⟩
    (le_min (ht₁.trans hL) (le_min (hd₁.trans hj) (hd₁.trans hj'))) hνδ
    (hu j ⟨hsl, hsr⟩).1.2


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
