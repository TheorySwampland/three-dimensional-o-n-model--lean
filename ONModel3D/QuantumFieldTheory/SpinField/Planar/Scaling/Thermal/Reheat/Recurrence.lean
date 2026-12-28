module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Countable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Uniform

/-! A condition on the heated lattice alone. Allow a bounded delay in
logarithmic radius, depending on the test. At each successful radius
the test may hold for just a subsequence of inverse mesh sizes. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat.Reconstruction (favorable)
open scoped Topology

def BoundedGaps (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (A : ℝ → Spacing → Prop) : Prop :=
  ∃ K : ℝ, ∀ᶠ s : ℝ in atTop, ∃ t ∈ Set.Icc 0 K, ∃ᶠ j in atTop,
    A (coupling T q u j) (zoomMesh _ (Real.exp_pos (s + t)) (reciprocal _ (hu j)))

def RecurrentSamples (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (V : Set (Point 2)) : Prop :=
  ∀ k : ℕ, ∃ m ≥ k, ∀ X ∈ sampleConfig V m, ∀ j : ℕ,
    BoundedGaps T q u hu (favorable X (1 / (j + 1 : ℝ)))

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
  {Q P Y : FieldLaw 2} {G : ℝ → ℝ} {η c C Δ : ℝ} {V : Set (Point 2)}
  {A : ℝ → Spacing → Prop}

/-- A bounded displacement may be chosen separately for each observed
radius. The limiting action fixes every scaling endpoint. -/
theorem BoundedGaps.rowTest (hr : BoundedGaps T q u hu A)
    (hS : IsRawField S) (ho : Orbit P G η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hm : ∀ r, flow P G r ∈ family S) (hY : Y ∈ Infrared.cluster P G)
    (hd : Scales Y Δ) : RowTest T q u hu P G Y A := by
  obtain ⟨K, hK⟩ := hr
  obtain ⟨s, hs, hy⟩ := ho.realize hY
  obtain ⟨v, hv, hw⟩ := exists_seq_forall_of_frequently (hs.eventually hK).frequently
  choose t ht ha using hw
  obtain ⟨r, _, k, hk, ht'⟩ := isCompact_Icc.tendsto_subseq ht
  have hl := hg.moving_action ho.strict.gap hc hC hS
    (Y := flow P G ∘ s ∘ v ∘ k) (fun _ => hm _)
    ((hy.1.comp hv).comp hk.tendsto_atTop) ht'
  simp only [Function.comp_apply, ho.action_flow, ho.action_fixed hY hd] at hl
  have hu' : Tendsto (fun i => s (v (k i)) + t (k i)) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (ht (k i)).1)
      ((hs.comp hv).comp hk.tendsto_atTop)
  exact ⟨fun i => Real.exp (s (v (k i)) + t (k i)), fun _ => Real.exp_pos _,
    Real.tendsto_exp_atTop.comp hu', hl, (Eventually.of_forall fun i => ha (k i)).frequently⟩

theorem RecurrentSamples.sample (hr : RecurrentSamples T q u hu V)
    (hopen : IsOpen V) (hne : V.Nonempty) (hz : 0 ∉ V)
    (hS : IsRawField S) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c) (hC : 0 < C)
    (hm : ∀ r, flow P (profile P) r ∈ family S) :
    SampleTests T q u hu P := by
  rintro Y hY ⟨d, hd⟩
  refine ⟨V, hopen, hne, hz, fun k => ?_⟩
  obtain ⟨n, hn, h⟩ := hr k
  exact ⟨n, hn, fun X hx j => (h X hx j).rowTest hS ho hg hc hC hm hY hd⟩

/-- Compactness upgrades a test on realizations of the endpoints to
a test valid at every sufficiently large logarithmic radius. -/
theorem Orbit.eventual_radii (ho : Orbit P (profile P) η)
    (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P))
    (hg : Growth η c C) (hc : 0 < c)
    (ha : ∀ Y ∈ Infrared.cluster P (profile P), ∀ (b : ℕ → Length.Band) (a z : ℕ → Spacing),
      Realization S b a z Y → ∀ᶠ i in atTop, A (b i) (a i)) :
    ∀ᶠ s : ℝ in atTop, ∀ᶠ j in atTop,
      A (coupling T q u j) (zoomMesh _ (Real.exp_pos s) (reciprocal _ (h.pos j))) := by
  by_contra hbad
  obtain ⟨s, hs, hw⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  obtain ⟨k, Y, hk, hy, _⟩ := ho.extract (R := Real.exp ∘ s)
    (Eventually.of_forall fun _ => Real.exp_pos _)
  have ht := (Real.tendsto_exp_atTop.comp hs).comp hk.tendsto_atTop
  have hY : Y ∈ Infrared.cluster P (profile P) := ⟨_, ht, hy.1⟩
  have he := ho.eventual_rows hS h hT hq hz hl hg hc (ha Y hY) (fun _ => Real.exp_pos _) ht hy.1
  obtain ⟨i, hi⟩ := he.exists
  exact hw (k i) hi

theorem RecurrentSamples.of_conformal (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (hf : ∀ Y ∈ Infrared.cluster P (profile P), ∃ Δ, Scales Y Δ ∧ Conformal (componentKernel Y) Δ)
    (h₀ : 0 ∉ V) : RecurrentSamples T q u h.pos V := by
  refine fun k => ⟨k, le_rfl, fun X hx j => ⟨0, ?_⟩⟩
  obtain ⟨hi, hv⟩ := sampleConfig_subset V k hx
  have ha : FirstZero.Ball.Away X := fun i he => h₀ (he ▸ hv i)
  have he := ho.eventual_radii (A := favorable X (1 / (j + 1 : ℝ))) hS h hT hq hz hl hg hc
    (fun Y hY _ _ _ hr => by
      obtain ⟨d, hd, hf'⟩ := hf Y hY
      exact hr.favorable_of_conformal hS hd hf' hi ha _ (by positivity))
  filter_upwards [he] with s hs
  refine ⟨0, ⟨le_rfl, le_rfl⟩, ?_⟩
  simpa only [add_zero] using hs.frequently

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
