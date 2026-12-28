module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Reading

/-! The magnetic step at adjacent actual times. Only the measured rows
of the raw table and of the zeroth correction multiplier occur in the
translation hypotheses. The word accuracies can have unrelated cutoffs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Asymptotics Filter Meet Reference
open scoped Topology

variable {α X E V : Type*} [Fintype α] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ℕ} {w : ℕ → ℝ} {y : ℕ → X} {k m : ℕ} {P : V →L[ℝ] E}
    {A : ℕ → FormalMultilinearSeries ℝ X (X →L[ℝ] V)}
    {f : ℕ → FormalMultilinearSeries ℝ X X} {raw : ℕ → FormalMultilinearSeries ℝ X V}
    {φ : ℕ → FormalMultilinearSeries ℝ X E} {Y : ℕ → FormalMultilinearSeries ℝ E V}
    {g : ℕ → FormalMultilinearSeries ℝ E E} {x : ℕ → E}

theorem advance_of_words (D : Detector α X)
    {t₀ t₁ : ℕ → Table α} {u₀ u₁ : Expansion ℕ α X}
    (c : Coordinates l w P raw f φ Y g)
    (h : Factor l w (fun s => (Y s).comp (φ s) - raw s) f A)
    (h' : Factor l (fun s => w (s+1)) (fun s => (Y (s+1)).comp (φ (s+1)) - raw (s+1))
      (fun s => f (s+1)) (fun s => A (s+1)))
    (hw : Tendsto w l (𝓝 0)) (hn : ∀ s, 0 ≤ w s) (hnext : (fun s => w (s+1)) =O[l] w)
    (hy : y =O[l] w) (hstep : ∀ᶠ s in l, origin (f s) = y s)
    (h₀ : Accurate l y w t₀ u₀ D.sites) (h₁ : Accurate l y w t₁ u₁ D.sites)
    (he : ∀ᶠ s in l, f s = D.series u₁ s - D.series u₀ s)
    (hu : ∀ᶠ s in l, origin (f (s+1)) = D.eval (t₁ s) - D.eval (t₀ s))
    (hp : BoundedCoeff l (fun i => P.compFormalMultilinearSeries (raw i))) (hm : 1 ≤ m)
    (hr : (fun s => P (jet raw m y s - origin (raw (s+1)))) =O[l] fun s => w s ^ 2)
    (ha : (fun s => P.comp (origin (A s)) - P.comp (origin (A (s+1)))) =O[l] w)
    {z₀ : V} (hx : ∀ᶠ s in l,
      x s = P (origin (Y s) - z₀) ∧ x (s+1) = P (origin (Y (s+1)) - z₀))
    (hk : 1 ≤ k) :
    (fun s => jet φ k y s - (x (s+1) - x s)) =O[l] error y (fun s => w s + w (s+1)) k 2 := by
  have hs : Small l y w := ⟨hy.trans_tendsto hw, hw, Eventually.of_forall hn⟩
  have hf : (fun s => origin (f s)) =O[l] w :=
    hy.congr' (hstep.mono fun _ e => e.symm) EventuallyEq.rfl
  have ht := drift_of_words D h₀ h₁ he c.letter hs hy
  refine advance_of_first c h h' hs hy hf (Eventually.of_forall fun _ => hn _)
    hnext (projected_lower hp hm hs hy hr) (ht.congr' ?_ EventuallyEq.rfl) ha ?_ hk
  · filter_upwards [hu] with s hu'
    rw [hu']
  filter_upwards [hx] with s hs'
  rw [hs'.1, hs'.2, ← map_sub, sub_sub_sub_cancel_right]
  simp only [origin, FormalMultilinearSeries.comp_coeff_zero']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
