module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Factor

/-! Transfer a translation at two genuine visits through the moving
correction and then through the magnetic detector. Only values at the
latter visit are used. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Asymptotics Filter Finset Meet
open scoped Topology

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {w w' : ι → ℝ} {y : ι → X} {k N : ℕ} {P : V →L[ℝ] E}
    {A B : ι → FormalMultilinearSeries ℝ X (X →L[ℝ] V)}
    {f f' : ι → FormalMultilinearSeries ℝ X X} {raw raw' p q : ι → FormalMultilinearSeries ℝ X V}
    {φ : ι → FormalMultilinearSeries ℝ X E} {Y : ι → FormalMultilinearSeries ℝ E V}
    {g : ι → FormalMultilinearSeries ℝ E E}

theorem corrected_translation (h : Factor l w (fun s => p s - raw s) f A)
    (h' : Factor l w' (fun s => q s - raw' s) f' B) (hf : BoundedCoeff l f)
    (hn : ∀ᶠ s in l, 0 ≤ w s ∧ 0 ≤ w' s) (hs : Small l y (w + w'))
    (hr : (fun s => jet raw k y s - origin (raw' s)) =O[l] error y (w + w') k N)
    (hu : (fun s => jet f k y s - origin (f' s)) =O[l] error y (w + w') k N)
    (ha : (fun s => jet A k y s - origin (B s)) =O[l] error y (w + w') k N) :
    (fun s => jet p k y s - origin (q s)) =O[l] error y (w + w') k N := by
  have h₀ : Factor l (w + w') (fun s => p s - raw s) f A :=
    h.enlarge (hn.mono fun _ he => ⟨he.1, le_add_of_nonneg_right he.2⟩)
  have h₁ : Factor l (w + w') (fun s => q s - raw' s) f' B :=
    h'.enlarge (hn.mono fun _ he => ⟨he.2, le_add_of_nonneg_left he.1⟩)
  refine ((h₀.translate h₁ hf hs ha hu).add hr).congr_left fun s => ?_
  simp only [jet_eq_sum, term, origin, FormalMultilinearSeries.sub_apply, _root_.sub_apply,
    sum_sub_distrib]
  abel

/-- The two endpoint speeds are kept independently. A fixed translation
order for the raw table, the letter drift and the multiplier gives exactly
the same order for the corrected magnetic displacement. -/
theorem advance (c : Coordinates l w P raw f φ Y g)
    (h : Factor l w (fun s => (Y s).comp (φ s) - raw s) f A)
    (h' : Factor l w' (fun s => q s - raw' s) f' B)
    (hn : ∀ᶠ s in l, 0 ≤ w s ∧ 0 ≤ w' s) (hs : Small l y (w + w'))
    (hr : (fun s => jet raw k y s - origin (raw' s)) =O[l] error y (w + w') k N)
    (hu : (fun s => jet f k y s - origin (f' s)) =O[l] error y (w + w') k N)
    (ha : (fun s => jet A k y s - origin (B s)) =O[l] error y (w + w') k N)
    {d : ι → E} (hd : ∀ᶠ s in l, d s = P (origin (q s) - origin (Y s))) :
    (fun s => jet φ k y s - d s) =O[l] error y (w + w') k N := by
  have he := corrected_translation h h' c.letter hn hs hr hu ha
  refine (projected c.center c.project he).congr' ?_ EventuallyEq.rfl
  filter_upwards [hd] with s he'
  simp only [he', offset, origin, FormalMultilinearSeries.comp_coeff_zero']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
