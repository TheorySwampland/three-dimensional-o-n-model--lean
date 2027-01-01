module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Spread

import Mathlib.Tactic.GCongr

/-! Pointwise closeness of detector directions survives composition into every bounded cylinder probe on the full growing box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading Real
open Shift.Scale (radius Bounded bounded_radius)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {a : ℕ → ℝ} {j : ℕ → ℕ}
    {U V : ℕ → FormalMultilinearSeries ℝ X X}
    {H : ℕ → Row (Test.tests A) X}


open FormalMultilinearSeries

theorem block (ha : PositiveScale l a) (hp : Window.Prices g H) (hj : Tendsto j l g)
    (h : nearby l a U V) (hu : sheltered l a U) (hv : sheltered l a V)
    {d : ℕ} (c : Composition d) (B M : ℕ) :
    ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ n ≤ radius a B s, ∀ f : Reverse.Test A n, (∀ y, |f y| ≤ 1) →
      |Window.evaluate n f ((H (j s)).terms.compAlongComposition (U s) c (fun _ => x)) -
       Window.evaluate n f ((H (j s)).terms.compAlongComposition (V s) c (fun _ => x))| ≤
         a s ^ M := by
  obtain ⟨G,hG,hm⟩ := price_tests ha hp hj c.length B
  have hb := (hG.mul (Shift.Scale.constant ha (Nat.cast_nonneg (α := ℝ) c.length))).mul
    ((Shift.Scale.positive l a zero_le_one).pow (c.length-1))
  obtain ⟨p,hp'⟩ := payment hb ha M
  filter_upwards [spread hu c,spread hv c,difference ha h c p,hp',hm]
    with s hu' hv' hd hs hg x hx n hn f hf
  let T := (Window.evaluate n f).compContinuousMultilinearMap ((H (j s)).terms c.length)
  let u := (U s).applyComposition c (fun _ => x)
  let v := (V s).applyComposition c (fun _ => x)
  change |T u - T v| ≤ _
  rw [← Real.norm_eq_abs]
  refine (T.norm_image_sub_le u v).trans ?_
  rw [Fintype.card_fin]
  simp only [one_mul] at hs
  have hb' : max ‖u‖ ‖v‖ ≤ exp (window a s) := max_le (hu' x hx) (hv' x hx)
  have ht : ‖T‖ ≤ G s := hg n hn f hf
  have h₀ := (norm_nonneg _).trans ht
  have he : ‖u-v‖ ≤ a s^p := hd x hx
  refine le_trans ?_ hs
  gcongr

theorem transport_error (ha : PositiveScale l a) (hp : Window.Prices g H) (hj : Tendsto j l g)
    (h : nearby l a U V) (hu : sheltered l a U) (hv : sheltered l a V) (d B M : ℕ) :
    ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ n ≤ radius a B s, ∀ f : Reverse.Test A n, (∀ y, |f y| ≤ 1) →
      |Window.evaluate n f ((H (j s)).terms.comp (U s) d (fun _ => x)) -
       Window.evaluate n f ((H (j s)).terms.comp (V s) d (fun _ => x))| ≤ a s ^ M := by
  filter_upwards [eventually_all.mpr (fun c : Composition d => block ha hp hj h hu hv c B (M+1)),
    Lattice.absorb ha (Fintype.card (Composition d)) M] with s hs hm x hx n hn f hf
  simp only [FormalMultilinearSeries.comp,_root_.sum_apply,map_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun c _ => hs c x hx n hn f hf)).trans ?_)
  simpa only [sum_const,card_univ,nsmul_eq_mul] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
