module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling

/-! Determine the actual detector, the word coefficients and the
adjacent letter displacement in the same finite cylinder coordinates. -/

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

theorem Approximates.visit (D : Detector A X) (h : R.Approximates l a p t 0 D.sites)
    (hy : ∀ᶠ s in l, y s = D.eval (t s) - D.eval (R.table (b.law s 0)))
    (hv : ∀ i : Position l a, Input l a (fun s => v s (i.val s)))
    (hp : ∀ i : Position l a, Input l a (fun s => p s (i.val s) - b.law s (i.val s)))
    (ht : b.Taylor l a v p) :
    b.Visit (R.operator D) l a y v p := by
  refine ⟨?_,hv,hp,ht⟩
  intro k
  refine (h.readout D k).congr' ?_ EventuallyEq.rfl
  filter_upwards [hy] with s hs
  rw [hs,map_sub,R.operator_apply D (b.law s 0),sub_sub_sub_cancel_right]

/-- A zero reading on every finite word is tested solely on a
stationary variation of zero mass. It suffices to fix one actual
cylinder detector once and for all. -/
theorem select [CompleteSpace F] [FiniteDimensional ℝ X]
    {I : X →L[ℝ] E} (R : Cylinders A F) (hu : m u = 1)
    (hB : ∀ x, m (B x) = 0) (hC : ∀ d, m (C d) = m d)
    (hc : ‖C.comp (remove m u)‖ < 1)
    (hd : ∀ x d, m d = 0 → d = B (I x) + C d → (∀ s, R.read s d = 0) → x = 0) :
    ∃ D : Detector A X, Separates I B (C.comp (remove m u)) (R.operator D) := by
  have ht (x d) (he : d = B (I x) + (C.comp (remove m u)) d) :
      (∀ s, R.read s d = 0) → x = 0 := by
    have hz : m d = 0 := by
      conv_lhs => rw [he]
      rw [map_add,ContinuousLinearMap.comp_apply,hB,hC,remove_zero hu,add_zero]
    rw [ContinuousLinearMap.comp_apply,remove_eq hz] at he
    exact hd _ _ hz he
  obtain ⟨D,hD,_⟩ := R.stationary hc ht
  exact ⟨D,hD⟩

variable {L : E →L[ℝ] E} {P : E →L[ℝ] X} {ρ K : ℝ}
    {T : Potential S U L P ρ K} {n : ι → ℕ}

/-- Choose one finite cylinder and one series for every word on
the base side. Subsequent real trajectories only enter through
the two actual updates and the approximation by their true tables. -/
theorem generate [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ X] [CompleteSpace X]
    (R : Cylinders A F) (h : SplitRight T) (hρ : 0 < ρ) (hm : Mass b m) (hu : m u = 1)
    (hB : ∀ x, m (B x) = 0) (hC : ∀ d, m (C d) = m d) (hc : ‖C.comp (remove m u)‖ < 1)
    (hd : ∀ x d, m d = 0 → d = B (T.anchor x) + C d →
      (∀ s, R.read s d = 0) → x = 0)
    (hδ : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove m u) - (baseline (b.posterior s i)).comp (remove m u)‖ +
        (‖L-first (b.forward s i)‖ + ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l b.law) (hT : Growth l b.forward) (hU : Growth l b.posterior) :
    ∃ (D : Detector A X) (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))),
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
  obtain ⟨D,hD⟩ := R.select hu hB hC hc hd
  obtain ⟨r,hr,_,hf,ho,_,hb⟩ := Coupling.generate h hρ hm hu hc hD hδ he hQ hT hU
  refine ⟨D,r,R.word_bound hQ hr,hf,?_,?_⟩
  · intro s
    rw [ho,R.operator_apply,R.operator_apply]
  intro a y v p t ha hn hy h₀ hv hp hz ht hh
  have hvp := (hh 0 D.sites).visit D h₀ hv hp ht
  have hv' := hb a y v p ha hn hy hvp hz
  exact ⟨fun i S => (hh i S).accurate ha hv',
    hv'.adjacent ha ((hh 0 D.sites).readout D) ((hh 1 D.sites).readout D),hv'⟩

end Cylinders

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Detection
