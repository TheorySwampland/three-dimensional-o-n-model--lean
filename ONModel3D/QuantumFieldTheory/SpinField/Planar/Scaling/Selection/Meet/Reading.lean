module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Projection
import Mathlib.Tactic.Linarith

/-! The tower of actual letter reports supplies the signed law in
the nonlinear comparison. One detector reads the whole expansion. -/

@[expose] public section
noncomputable section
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

theorem Sample.norm_law {q : Letters A} (Q : Sample B q) : ‖Q.law‖ ≤ ‖Q.embed‖ := by
  have hm : ‖mark q MeasurableSet.univ‖ = 1 := by
    have he := overlap q MeasurableSet.univ MeasurableSet.univ
    rw [real_inner_self_eq_norm_sq,Set.univ_inter,probReal_univ] at he
    nlinarith only [he,norm_nonneg (mark q MeasurableSet.univ)]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  exact (norm_inner_le_norm (𝕜 := ℝ) (mark q MeasurableSet.univ) (Q.embed f)).trans
    (by rw [hm,one_mul]; exact Q.embed.le_opNorm _)

def Tests.mass (B : Tests A E) : (E →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ B.one

variable {q : ι → ℤ → Letters A} (Q : ∀ s i, Sample B (q s i)) (L : Exhaustion)
    {w : ℕ → ℕ → ℝ} {c : ℝ} {b : Base ι V (E →L[ℝ] ℝ)}

/-- The second law is read by the same signed functional for every
test. The entire functional variation is small, mass is exact, and
each fixed word is read to arbitrary order at its true probability. -/
theorem real (hq : b.law = laws Q) (p : ι → ℤ → Letters A)
    (ha : PositiveScale l a) (hr : Reports l a (reports L Q p) w)
    (H : ∀ s i, (reports L Q p s i).Control (w 2) c) :
    (∀ i : Position l a, Input l a (fun s => corrected b.law H s (i.val s) -
      b.law s (i.val s))) ∧
    (∀ i : Position l a, ∀ᶠ s in l, B.mass (corrected b.law H s (i.val s)) = 1) ∧
    ∀ i S, B.cylinders.Approximates l a (corrected b.law H)
      (fun s => entries (p s i)) i S := by
  rw [hq]
  exact hr.readings ha H (e := B.one) (fun s i => (Q s i).law_one)
    (fun s i n x _ => (Q s i).average_one (L.box n) x) (pattern L Q p l)

variable {P : V →L[ℝ] X} {F : V →L[ℝ] V} {ρ K : ℝ} {T : Potential S U F P ρ K}
    {G : V →L[ℝ] E →L[ℝ] ℝ} {C : (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ}
    {u : E →L[ℝ] ℝ}

/-- Generate the expansion at the true moving law and apply it to
any second letter law. All scalar words, the detector and the adjacent
drift use this expansion. No formal state is supplied at the second law. -/
theorem generate [CompleteSpace V] [FiniteDimensional ℝ X] [CompleteSpace X]
    (h : SplitRight T) (hρ : 0 < ρ) (hq : b.law = laws Q)
    (h₀ : ∀ s i d, baseline (b.posterior s i) d B.one = d B.one)
    (h₁ : ∀ s i k (z : Fin (k+1) → V) d, b.posterior s i (k+1) z d B.one = 0)
    (hu : u B.one = 1)
    (hG : ∀ x, G x B.one = 0) (hC : ∀ d, C d B.one = d B.one)
    (hc : ‖C.comp (remove B.mass u)‖ < 1)
    (hd : ∀ x (d : E →L[ℝ] ℝ), d B.one = 0 → d = G (T.anchor x) + C d →
      (∀ S w, d (B.word S w) = 0) → x = 0)
    (hδ : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove B.mass u) - (baseline (b.posterior s i)).comp (remove B.mass u)‖ +
        (‖F-first (b.forward s i)‖ + ‖G-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l (fun s i => ‖(Q s i).embed‖))
    (hT : Growth l b.forward) (hU : Growth l b.posterior) :
    ∃ (D : Detector A X) (r : ι → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))),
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
  obtain ⟨D,r,hw,hf,ho,hb'⟩ := B.cylinders.generate h hρ hm hu hG hC hc
    (fun x d hz he' hs => hd x d hz he' (fun S w => congrFun (hs S) w)) hδ he hq' hT hU
  refine ⟨D,r,hw,hf,?_,?_⟩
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
