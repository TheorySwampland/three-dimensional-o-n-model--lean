module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane.Source
import Mathlib.Tactic.Ring

/-! The terminal estimates needed for the word are scalar, single
channel estimates at fixed degree. The three finite sums over rays,
degrees and channels fit inside the quarter-power allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane

open Filter Finset PowerSeries Real

variable {ι : Type*} {l : Filter ι} {a : ι → ℝ} {t : ι → Change}
    {f : ∀ s, Panel (t s)}

structure Cells (l : Filter ι) (a : ι → ℝ) (t : ι → Change) (f : ∀ s, Panel (t s)) : Prop where
  fits : ∀ᶠ s in l, Fits (t s) (a s) (f s)
  source : ∀ r j d : ℕ, ∀ᶠ s in l, ∀ i ∈ (t s).legs.insertNone, ∀ u,
    ∑ x ∈ (t s).atoms, (t s).q x * |coeff j (sample (r:ℝ) (f s x i u))|^d ≤
      (√(√(a s)))⁻¹
  target : ∀ j d : ℕ, ∀ᶠ s in l, ∀ i ∈ (t s).legs.insertNone, ∀ u,
    ∑ x ∈ (t s).atoms, (t s).p x * |coeff j (shifted (t s) x i u)|^d ≤
      (√(√(a s)))⁻¹

theorem Cells.single (h : Cells l a t f) (ha : Meet.PositiveScale l a) (k m d : ℕ) :
    ∀ᶠ s in l, (t s).Single k m d (a s) (√(a s))⁻¹ (√(a s))⁻¹ := by
  let U := 16^d * (3^(d+1) * (interpolationCost m k ^ d *
    ((m+1:ℝ)^(d+1)*(m+1:ℝ)^(d+1))))
  let V := 16^d * (3^(d+1) * (k+1:ℝ)^(d+1))
  have h₁ := (eventually_all_finset (range (m+1))).mpr fun r _ =>
    (eventually_all_finset (range (m+1))).mpr fun j _ => h.source r j d
  have h₂ := (eventually_all_finset (range (k+1))).mpr fun j _ => h.target j d
  filter_upwards [ha.pos, h.fits, h₁, h₂, quarter_absorb ha U, quarter_absorb ha V]
    with s hs hf hp hq hU hV i hi
  constructor
  · exact (hf.original_moment hs i (fun u r hr j hj => hp r hr j hj i hi u) k).trans
      (le_trans (le_of_eq (by unfold U; ring)) hU)
  · exact (shifted_moment (t s) i (fun u j hj => hq j hj i hi u)).trans
      (le_trans (le_of_eq (by unfold V; ring)) hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Plane
