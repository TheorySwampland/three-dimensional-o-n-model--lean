module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Shift.Scale.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.Capacity

import Mathlib.Tactic.Linarith

/-! Pushed bounded tests give every diagonal detector coefficient to arbitrary precision, uniformly on the unit ball. -/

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

def nearby (l : Filter ℕ) (a : ℕ → ℝ)
    (U V : ℕ → FormalMultilinearSeries ℝ X X) : Prop :=
  ∀ d M : ℕ, ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
    ‖U s d (fun _ => x) - V s d (fun _ => x)‖ ≤ a s^M

def sheltered (l : Filter ℕ) (a : ℕ → ℝ) (U : ℕ → FormalMultilinearSeries ℝ X X) : Prop :=
  ∀ d : ℕ, ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ‖U s d (fun _ => x)‖ ≤ Real.exp (window a s)

omit [MeasurableSpace A] [BorelSpace A] in
theorem detect (ha : PositiveScale l a) (hN : D.sites ⊆ box N)
    (h : Pushed l a j hc R F) :
    nearby l a (fun s => (measured_rows (Jet.row R F) (j s)).forward (D.pull K))
      (fun s => axis D R F (j s)) := by
  intro d M
  filter_upwards [h d 1 (M+1),ha.window_top.eventually_ge_atTop (N:ℝ),
    Lattice.absorb ha (price D) M] with s hs hn hδ x hx
  have hi : N ≤ ⌈Real.exp (((1:ℕ):ℝ)*window a s)⌉₊ := by
    rw [Nat.cast_one,one_mul]
    exact Nat.cast_le.mp (le_trans (hn.trans (by linarith [Real.add_one_le_exp (window a s)] :
      window a s ≤ Real.exp (window a s))) (Nat.le_ceil _))
  exact (detector hc D hN _ _ (hs d le_rfl x hx N hi)).trans hδ

omit [FiniteDimensional ℝ X] in
theorem protection {U V : ℕ → FormalMultilinearSeries ℝ X X}
    (ha : PositiveScale l a) (h : nearby l a U V)
    (hv : ∀ d, ∃ C : ℝ, ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ‖V s d (fun _ => x)‖ ≤ C) :
    sheltered l a U ∧ sheltered l a V := by
  have hb (d : ℕ) : ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 →
      ‖U s d (fun _ => x)‖ ≤ Real.exp (window a s) ∧
      ‖V s d (fun _ => x)‖ ≤ Real.exp (window a s) := by
    obtain ⟨C,hC⟩ := hv d
    filter_upwards [h d 0,hC,ha.window_top.eventually_ge_atTop C] with s he hc hL x hx
    have h₁ := he x hx
    rw [pow_zero] at h₁
    have h₂ := norm_le_norm_sub_add (U s d (fun _ => x)) (V s d (fun _ => x))
    constructor <;> linarith only [hc x hx,hL,h₁,h₂,Real.add_one_le_exp (window a s)]
  exact ⟨fun d => (hb d).mono fun _ hs _ hx => (hs _ hx).1,
    fun d => (hb d).mono fun _ hs _ hx => (hs _ hx).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
