module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Compose

import Mathlib.Tactic.Linarith

/-! Combine the same-panel and adjacent-panel estimates at the pullback detector of the first measured row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading
open scoped Topology Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {S R j : ℕ → ℕ}


open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m : ℕ} {K : Channel (width m) A}


open Overlap (pushTest)

variable {n : ℕ} {T : Finset Site}



open Shift.Scale (radius)
open Overlap (axis Pushed)
variable {l g : Filter ℕ} {a : ℕ → ℝ} {D : Detector A X} {F : Jet.Laws A X S}
    {hc : Mixing.Interior K} {N : ℕ}


open Overlap (Agrees)

def paired (l : Filter ℕ) (a : ℕ → ℝ) (j : ℕ → ℕ) (hc : Mixing.Interior K)
    (D : Detector A X) (R : ℕ → ℕ) (F : Jet.Laws A X S) : Prop :=
  let H := measured_rows (Jet.row R F)
  ∀ k B M : ℕ, ∀ᶠ s in l, ∀ d ≤ k, ∀ x : X, ‖x‖ ≤ 1 →
    ∀ n ≤ radius a B s, ∀ f : Reverse.Test A n, (∀ y, |f y| ≤ 1) →
      |Window.evaluate (combine n m) (pushTest hc n f) ((H (j s)).terms d (fun _ => x)) -
       Window.evaluate n f
         ((H (j s+1)).terms.comp ((H (j s)).forward (D.pull K)) d (fun _ => x))| ≤ a s^M

omit [MeasurableSpace A] [BorelSpace A] in
theorem pair (ha : PositiveScale l a) (hj : Tendsto j l g) (hj' : Tendsto (fun s => j s+1) l g)
    (hN : D.sites ⊆ box N) (hp : Window.Prices g (measured_rows (Jet.row R F)))
    (haxis : ∀ d, ∃ C : ℝ, ∀ᶠ s in g, ∀ x : X, ‖x‖ ≤ 1 →
      ‖axis D R F s d (fun _ => x)‖ ≤ C)
    (h : Pushed l a j hc R F) (h' : Agrees l a j D R F) :
    paired l a j hc D R F := by
  have hd := detect ha hN h
  have hcost (d : ℕ) : ∃ C : ℝ, ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
      ‖axis D R F (j s) d (fun _ => x)‖ ≤ C := by
    obtain ⟨C,hC⟩ := haxis d
    exact ⟨C,hj.eventually hC⟩
  obtain ⟨hu,hv⟩ := protection ha hd hcost
  intro k B M
  have he := (eventually_all_finset (range (k+1))).mpr
    (fun d _ => transport_error ha hp hj' hd hu hv d B (M+1))
  filter_upwards [h k B (M+1),h' k B (M+1),he,Lattice.absorb ha 3 M]
    with s hs ht he hsum d hd x hx n hn f hf
  have hu' := hs d hd x hx n hn f hf
  have hv' := ht d hd x hx n hn f hf
  have he' := he d (mem_range_succ_iff.mpr hd) x hx n hn f hf
  rw [abs_sub_comm] at he'
  have hh := (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add hu' hv')) he')
  exact hh.trans (by linarith only [hsum])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
