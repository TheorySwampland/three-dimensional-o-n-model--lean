module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Approach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Reading

/-! Compute stationary and restarted readings with one visit-independent limiting profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open scoped Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} {n : ℕ → ℕ}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
    {D : Detector A X} {L : Transform V (E →L[ℝ] ℝ)} {H : FormalMultilinearSeries ℝ V V}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}
    {Λ : Reading.Exhaustion} {a : ℕ → ℝ} {y : ℕ → X}

theorem Approach.origin (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r) (s : ℕ) :
    Path.origin (t.drift (B.cylinders.operator D) r s) = displacement D z s := by
  rw [t.drift_origin _ hs.zero,Cylinders.operator_apply,Cylinders.operator_apply,h.table,h.table]
  rfl

/-- At any second genuine trajectory the same columns compute all
words and the detector increment. -/
theorem Approach.compare (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    {z' : ℕ → ℤ → Letters A}
    (ha : PositiveScale l a) (hn : Large l a n) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hx : ∀ᶠ s in l, y s = D.read (z' s 0) - D.read (z s 0))
    (hv : Comparison l a Z₀ Λ t z') :
    (∀ i S, Accurate l y a (fun s => entries (z' s i)) (B.cylinders.words t r i) S) ∧
    Path.Move.Agree l a (Path.Move.values (t.drift (B.cylinders.operator D) r) (fun _ => y))
      (fun _ => displacement D z') := by
  obtain ⟨v,d,c,hc,hw,hv,ht⟩ := hv
  obtain ⟨hp,hz,hh⟩ := Reading.real Z₀ Λ h.law z' ha hw hc
  have he : ∀ᶠ s in l, y s =
      D.eval (entries (z' s 0)) - D.eval (B.cylinders.table (t.law s 0)) := by
    filter_upwards [hx] with s h₀
    rw [h.table]
    exact h₀
  have h₀ := (hh 0 D.sites).visit D he hv hp ht
  have along := hs.trajectory a y v _ ha hn hy h₀ hz
  exact ⟨fun i S => (hh i S).accurate ha along,
    along.adjacent ha ((hh 0 D.sites).readout D) ((hh 1 D.sites).readout D)⟩

theorem Approach.fits (b : Basis ι ℝ X) [l.NeBot] (h : Approach l n t Z₀ H L Q u₀)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (ha : PositiveScale l a) (hn : Large l a n) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hx : ∀ᶠ s in l, y s = D.read q - D.read (z s 0))
    (hv : Comparison l a Z₀ Λ t (fun _ _ => q)) :
    Limits l b (B.cylinders.words t r) (profile b B q P) := by
  have h₀ : Tendsto y l (𝓝 0) := (IsBigO.of_norm_eventuallyLE hy).trans_tendsto ha.zero
  have hh := h.compare (z' := fun _ _ => q) hs ha hn hy hx hv
  exact profile_limit (q := q) b hr hs h.bound h₀ ha.zero hh.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
