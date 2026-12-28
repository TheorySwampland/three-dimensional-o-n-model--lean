module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Active

/-! The local occupancy and pair-count tests used before processing
a level. They see the stopping sets through that level only. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset MeasureTheory Scale StatisticalMechanics
open Budget.Geometry (location)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {U : Finset Site}

def separation (α : ℝ) := margin α / 64
def tolerance (α : ℝ) := separation α / 128

def crowd (u : ℕ) (x : ℝ) := N^(t.δ - 3 + 3*x) * t.survival u

def nearby (ω : t.Ω U) (z : t.Stops U) (u : ℕ) (b : ↥(t.B U)) (x : ℝ) :=
  (t.selected ω ∩ t.alive u z).filter fun a =>
    dist (location t.r ω a) (location t.r ω b) ≤ t.r * N^x

def pairs (ω : t.Ω U) (z : t.Stops U) (u v : ℕ) (b : ↥(t.B U)) (y x : ℝ) :=
  (t.nearby ω z u b y ×ˢ t.nearby ω z v b y).filter fun p =>
    p.1 ≠ p.2 ∧ dist (location t.r ω p.1) (location t.r ω p.2) ≤ t.r * N^x

structure Sparse (ω : t.Ω U) (i : ℕ) (z : t.Stops U) : Prop where
  single : ∀ u ≤ i, ∀ b : ↥(t.B U), ∀ x ∈ Set.Icc 0 (t.height (i+1)),
    ((t.nearby ω z u b x).card : ℝ) ≤ N^(tolerance t.α) * (1 + t.crowd u x)
  apart : ∀ u ≤ i, ∀ v ≤ i, |t.height u - t.height v| ≤ separation t.α →
    ∀ b ∈ t.selected ω ∩ t.alive u z, ∀ c ∈ t.selected ω ∩ t.alive v z, b ≠ c →
      t.r * N^(max (t.height u) (t.height v) + separation t.α) ≤
        dist (location t.r ω b) (location t.r ω c)
  pair : ∀ u ≤ i, ∀ v ≤ i, ∀ b : ↥(t.B U), ∀ x ∈ Set.Icc 0 (t.height (i+1)),
    ((t.pairs ω z u v b (t.height (i+1)) x).card : ℝ) ≤ N^(tolerance t.α) *
      (1 + t.crowd u x + t.crowd v x + t.crowd u (t.height (i+1)) * t.crowd v x)

def good (ω : t.Ω U) (i : ℕ) := {z | t.Sparse ω i z}

private theorem sparse_transfer (ω : t.Ω U) (i : ℕ) (z z' : t.Stops U)
    (hz : ∀ u ≤ i, t.alive u z = t.alive u z') (h : t.Sparse ω i z) :
    t.Sparse ω i z' := by
  constructor
  · intro u hu b x hx
    simpa only [nearby,hz u hu] using h.single u hu b x hx
  · intro u hu v hv
    rw [← hz u hu,← hz v hv]
    exact h.apart u hu v hv
  · intro u hu v hv b x hx
    simpa only [pairs,nearby,hz u hu,hz v hv] using h.pair u hu v hv b x hx

theorem good_adapted (ω : t.Ω U) (i : ℕ) : t.Adapted i (t.good ω i) :=
  fun z z' h => ⟨t.sparse_transfer ω i z z' h,t.sparse_transfer ω i z' z
    (fun u hu => (h u hu).symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
