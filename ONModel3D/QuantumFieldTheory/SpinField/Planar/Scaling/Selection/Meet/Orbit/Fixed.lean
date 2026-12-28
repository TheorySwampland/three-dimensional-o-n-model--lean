module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

/-! Expansions measured by a prescribed separating detector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection

open Reference Coupling Asymptotics Filter Finset
open scoped Classical
open scoped Topology

open Green Resolvent Posterior Trajectory

namespace Cylinders

variable {ι A E F X S U : Type*} [Fintype A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {b : Base ι E F} {R : Cylinders A F} {l : Filter ι} {a δ : ι → ℝ}
    {v : ι → ℤ → E} {p : ι → ℤ → F} {t : ι → Table A} {y : ι → X}
    {m : F →L[ℝ] ℝ} {u : F} {B : E →L[ℝ] F} {C : F →L[ℝ] F}

variable {L : E →L[ℝ] E} {P : E →L[ℝ] X} {ρ K : ℝ}
    {T : Potential S U L P ρ K} {n : ι → ℕ}

/-- Use a fixed separating finite detector throughout the expansion. -/
theorem generate_fixed [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ X] [CompleteSpace X]
    (R : Cylinders A F) (h : SplitRight T) (hρ : 0 < ρ) (hm : Mass b m) (hu : m u = 1)
    (hc : ‖C.comp (remove m u)‖ < 1)
    (D : Detector A X) (hD : Separates T.anchor B (C.comp (remove m u)) (R.operator D))
    (hδ : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove m u) - (baseline (b.posterior s i)).comp (remove m u)‖ +
        (‖L-first (b.forward s i)‖ + ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l b.law) (hT : Growth l b.forward) (hU : Growth l b.posterior) :
    ∃ (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))),
      (∀ i S w, BoundedCoeff l (R.words b r i S w)) ∧
      BoundedCoeff l (b.drift (R.operator D) r) ∧
      (∀ s, Path.origin (b.drift (R.operator D) r s) =
        D.eval (R.table (b.law s 1)) - D.eval (R.table (b.law s 0))) ∧
      ∀ (a : ι → ℝ) (y : ι → X) (v : ι → ℤ → E) (p : ι → ℤ → F)
        (t : ι → ℤ → Table A),
        PositiveScale l a → Large l a n → (∀ᶠ s in l, ‖y s‖ ≤ a s) →
        (∀ᶠ s in l, y s = D.eval (t s 0) - D.eval (R.table (b.law s 0))) →
        (∀ i : Position l a, Input l a (fun s => v s (i.val s))) →
        (∀ i : Position l a, Input l a (fun s => p s (i.val s) - b.law s (i.val s))) →
        (∀ i : Position l a, ∀ᶠ s in l, m (p s (i.val s)) = 1) →
        b.Taylor l a v p →
        (∀ i S, R.Approximates l a p (fun s => t s i) i S) →
        (∀ i S, Accurate l y a (fun s => t s i) (R.words b r i) S) ∧
        Path.Move.Agree l a (Path.Move.values (b.drift (R.operator D) r) (fun _ => y))
          (fun _ s => D.eval (t s 1) - D.eval (t s 0)) ∧
        b.Along l a r y v p := by
  obtain ⟨r,hr,_,hf,ho,_,hb⟩ := Coupling.generate h hρ hm hu hc hD hδ he hQ hT hU
  refine ⟨r,R.word_bound hQ hr,hf,?_,?_⟩
  · intro s
    rw [ho,R.operator_apply,R.operator_apply]
  intro a y v p t ha hn hy h₀ hv hp hz ht hh
  have hvp := (hh 0 D.sites).visit D h₀ hv hp ht
  have hv' := hb a y v p ha hn hy hvp hz
  exact ⟨fun i S => (hh i S).accurate ha hv',
    hv'.adjacent ha ((hh 0 D.sites).readout D) ((hh 1 D.sites).readout D),hv'⟩

end Cylinders

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading

open MeasureTheory Reference Asymptotics Filter Finset
open scoped Classical RealInnerProductSpace
open scoped Topology

open Clipping Detection Green Resolvent Posterior Trajectory Coupling

variable {ι : Type*} {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V X S U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {B : Tests A E} {l : Filter ι} {a δ : ι → ℝ} {n : ι → ℕ}

variable {q : ι → ℤ → Letters A} (Q : ∀ s i, Sample B (q s i)) (L : Exhaustion)
    {w : ℕ → ℕ → ℝ} {c : ℝ} {b : Base ι V (E →L[ℝ] ℝ)}

variable {P : V →L[ℝ] X} {F : V →L[ℝ] V} {ρ K : ℝ} {T : Potential S U F P ρ K}
    {G : V →L[ℝ] E →L[ℝ] ℝ} {C : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ}
    {u : E →L[ℝ] ℝ}

/-- Keeping the detector fixed is essential when comparing two
different sequences of approaches to the same center. -/
theorem generate_fixed [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]
    (h : SplitRight T) (hρ : 0 < ρ) (hq : b.law = laws Q)
    (h₀ : ∀ s i d, baseline (b.posterior s i) d B.one = d B.one)
    (h₁ : ∀ s i k (z : Fin (k+1) → V) d, b.posterior s i (k+1) z d B.one = 0)
    (hu : u B.one = 1)
    (hc : ‖C.comp (remove B.mass u)‖ < 1)
    (D : Detector A X)
    (hD : Separates T.anchor G (C.comp (remove B.mass u)) (B.cylinders.operator D))
    (hδ : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove B.mass u) - (baseline (b.posterior s i)).comp (remove B.mass u)‖ +
        (‖F-first (b.forward s i)‖ + ‖G-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l (fun s i => ‖(Q s i).embed‖))
    (hT : Growth l b.forward) (hU : Growth l b.posterior) :
    ∃ (r : ι → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))),
      (∀ i S w, BoundedCoeff l (B.cylinders.words b r i S w)) ∧
      BoundedCoeff l (b.drift (B.cylinders.operator D) r) ∧
      (∀ s, Path.origin (b.drift (B.cylinders.operator D) r s) =
        D.read (q s 1) - D.read (q s 0)) ∧
      ∀ (a : ι → ℝ) (y : ι → X) (v : ι → ℤ → V) (p : ι → ℤ → Letters A)
        (w : ℕ → ℕ → ℝ) (c : ℝ) (H : ∀ s i, (reports L Q p s i).Control (w 2) c),
        PositiveScale l a → Large l a n → (∀ᶠ s in l, ‖y s‖ ≤ a s) →
        (∀ᶠ s in l, y s = D.read (p s 0) - D.read (q s 0)) →
        Reports l a (reports L Q p) w →
        (∀ i : Position l a, Input l a (fun s => v s (i.val s))) →
        b.Taylor l a v (corrected b.law H) →
        (∀ i S, Accurate l y a (fun s => entries (p s i)) (B.cylinders.words b r i) S) ∧
        Path.Move.Agree l a (Path.Move.values (b.drift (B.cylinders.operator D) r) (fun _ => y))
          (fun _ s => D.read (p s 1) - D.read (p s 0)) ∧
        b.Along l a r y v (corrected b.law H) := by
  have hm : Mass b B.mass := by
    refine ⟨?_,h₀,h₁⟩
    intro s i
    rw [hq]
    exact (Q s i).law_one
  have hq' : Mild l b.law := by
    rw [hq]
    exact hQ.mono (Eventually.of_forall fun s i => (Q s i).norm_law)
  have hb (s : ι) (i : ℤ) : B.cylinders.table (b.law s i) = entries (q s i) := by
    rw [hq]; exact (Q s i).entries_eq
  obtain ⟨r,hw,hf,ho,hb'⟩ := B.cylinders.generate_fixed h hρ hm hu hc D hD hδ he hq' hT hU
  refine ⟨r,hw,hf,?_,?_⟩
  · intro s
    rw [ho,hb,hb]
    rfl
  intro a y v p w c H ha hn hy hx hr hv ht
  obtain ⟨h₁,h₂,h₃⟩ := real Q L hq p ha hr H
  refine hb' a y v _ (fun s i => entries (p s i)) ha hn hy ?_ hv h₁ h₂ ht h₃
  filter_upwards [hx] with s hs
  rw [hb]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading
