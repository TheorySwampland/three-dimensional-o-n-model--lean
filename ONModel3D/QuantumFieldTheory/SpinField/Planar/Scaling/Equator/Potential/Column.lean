module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Upper

/-! The angular subsequence formula and the physical loop reading use
the same realizing column. A second column is allowed to choose a
different subsequence and a different offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
  {S : ℝ → X → X} {δ : X → ℝ} {V : ℕ → ℝ → ℝ → ℝ}
  {D : Delay} {E : Experiment K} {C : ℝ} {P : X} {t : ℕ → ℝ}

/-- Radial speed selected by the field, in the units of the angular table. -/
def speed (S : ℝ → X → X) (δ : X → ℝ) (P : X) (u : ℝ) : ℝ :=
  Real.pi * δ (S u P)

/-- Data from the radial limit and the two contacts on an extracted
sequence. The profile is quantified inside the choice of subsequence. -/
structure Column (Y : ℝ → X) (K : Set X) (S : ℝ → X → X) (δ : X → ℝ)
    (V : ℕ → ℝ → ℝ → ℝ) (D : Delay) (E : Experiment K) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  order : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y
  lower : ∀ P ∈ K, ∀ t, 0 < δ (S t P) → ∀ᶠ u in 𝓝 t, 0 < δ (S u P)
  extract : ∀ t : ℕ → ℝ, ∀ P ∈ K, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
    ∃ (σ : ℕ → ℕ) (f : ℝ → ℝ), Tendsto σ atTop atTop ∧
      Trace f (speed S δ P) C ∧ Reads V (t ∘ σ) f ∧ E.Reports D P f (speed S δ P)

/-- The same physical test and delay distribution must work on every column. -/
def Input (Y : ℝ → X) (K : Set X) (S : ℝ → X → X) (δ : X → ℝ)
    (V : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∃ (D : Delay) (E : Experiment K) (C : ℝ), Column Y K S δ V D E C

/-- Translation of the realizing times gives the prescribed orbit. -/
def Shift (Y : ℝ → X) (K : Set X) (S : ℝ → X → X) : Prop :=
  ∀ t : ℕ → ℝ, ∀ P ∈ K, Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 P) →
    ∀ s, Tendsto (fun i => Y (t i + s)) atTop (𝓝 (S s P))

theorem Shift.invariant (h : Shift Y K S) (hy : Trajectory Y K)
    (hP : P ∈ K) (s : ℝ) : S s P ∈ K := by
  obtain ⟨t, ht, hl⟩ := (hy.mem P).mp hP
  exact (hy.mem _).mpr ⟨_, tendsto_atTop_add_const_right atTop s ht, h t P hP ht hl s⟩

namespace Column

/-- All profiles admitted by the physical experiment at P coincide. -/
theorem unique (h : Column Y K S δ V D E C) (hy : Trajectory Y K) (hP : P ∈ K) :
    ∃! f, Trace f (speed S δ P) C ∧ E.Reports D P f (speed S δ P) := by
  obtain ⟨t, ht, hl⟩ := (hy.mem P).mp hP
  obtain ⟨_, f, _, hf, _, hr⟩ := h.extract t P hP ht hl
  exact ⟨f, ⟨hf, hr⟩, fun _ hg => hg.2.unique hr hg.1 hf hP⟩

/-- The profile applies to the original realization, uniformly in the two
labels. No diagonal convergence of aperture and spacing was assumed. -/
theorem reads (h : Column Y K S δ V D E C) (hP : P ∈ K) {f : ℝ → ℝ}
    (hf : Trace f (speed S δ P) C) (hr : E.Reports D P f (speed S δ P))
    (ht : Tendsto t atTop atTop) (hl : Tendsto (Y ∘ t) atTop (𝓝 P)) : Reads V t f := by
  refine Reads.of_subsequences h.order fun σ hσ => ?_
  obtain ⟨τ, g, hτ, hg, hv, he⟩ := h.extract (t ∘ σ) P hP (ht.comp hσ) (hl.comp hσ)
  exact ⟨τ, hτ, (he.unique hr hg hf hP) ▸ hv⟩

theorem profiles (h : Column Y K S δ V D E C) (hy : Trajectory Y K) :
    ∃ F : X → ℝ → ℝ, ∀ P ∈ K, Trace (F P) (speed S δ P) C ∧
      E.Reports D P (F P) (speed S δ P) := by
  classical
  have hp (P : X) : ∃ f, P ∈ K → Trace f (speed S δ P) C ∧ E.Reports D P f (speed S δ P) := by
    by_cases hP : P ∈ K
    · obtain ⟨f, hf⟩ := (h.unique hy hP).exists
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun hm => (hP hm).elim⟩
  choose F hF using hp
  exact ⟨F, hF⟩

theorem translate (h : Column Y K S δ V D E C) (hy : Trajectory Y K) (hs : Shift Y K S)
    {F : X → ℝ → ℝ} (hf : ∀ P ∈ K, Trace (F P) (speed S δ P) C ∧
      E.Reports D P (F P) (speed S δ P)) (hP : P ∈ K) (s u : ℝ) :
    F (S s P) u = F P (s + u) := by
  obtain ⟨t, ht, hl⟩ := (hy.mem P).mp hP
  have hm := hs.invariant hy hP s
  have ha := h.reads hP (hf P hP).1 (hf P hP).2 ht hl
  have hb := h.reads hm (hf _ hm).1 (hf _ hm).2 (tendsto_atTop_add_const_right atTop s ht)
    (hs t P hP ht hl s)
  exact congrFun (hb.unique (ha.shift s)) u

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
