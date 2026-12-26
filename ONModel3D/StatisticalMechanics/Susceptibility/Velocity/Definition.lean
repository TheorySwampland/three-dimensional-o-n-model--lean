module

public import ONModel3D.StatisticalMechanics.Susceptibility.Moment.Steps
public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Definition

/-! The zero-field and positive-field kernels in the two velocity tests
of secondaxis/window (3)–(5). We keep the single-component normalization
of the finite phase comparison until converting to the full box sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity

open PhaseDiagram Filter
open PhaseDiagram.Threshold (Side Cube project)
open Stiffness.Slab (torusKernel)
open QuantumFieldTheory.SpinField
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open scoped Topology

variable {V : Type}

/-- Pair sum with an arbitrary test on a finite region. -/
def pair [AddCommGroup V] (S : Finset V) (K : V → ℝ) (q : V → V → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, K (y-x) * q x y

def gap (f : V → ℝ) (x y : V) : ℝ := (f x - f y)^2

def weak [DecidableEq V] (S : Finset V) (h : ℝ) (x : V) : ℝ :=
  if x ∈ S then h else 0

def G (x : Site) : ℝ := spinTwoPoint (XY.freeState betaChi) x / 2

def periodic (h : ℝ) (L : Side) : Cube L → ℝ :=
  torusKernel (N := 2) 0 1 betaChi h (project L)

theorem periodic_nonneg (h : ℝ) (L : Side) (z : Cube L) : 0 ≤ periodic h L z :=
  Kernel.torus_nonneg (by decide) betaChi_pos.le z

theorem G_nonneg (x : Site) : 0 ≤ G x :=
  div_nonneg (NonGaussian.Threshold.twoPoint_nonneg free_at_chi x) (by norm_num)

theorem G_zero : G 0 = 1 / 2 := by rw [G, spinTwoPoint_zero]

theorem G_sum (r : ℕ) : ∑ z ∈ box r, G z = Moment.X r / 2 := by
  simp only [G, ← Finset.sum_div]
  rfl

theorem X_pos (r : ℕ) : 0 < Moment.X r :=
  NonGaussian.Threshold.boxSum_pos free_at_chi r

theorem tendsto_G (x : Site) :
    Tendsto (fun L : Side => periodic 0 L (project L x)) atTop (𝓝 (G x)) := by
  rw [G, XY.freeState_eq_isotropic betaChi_pos.le (uniqueIsotropic_two betaChi_pos)]
  have h := Kernel.tendsto_zero (N := 2) (i := 0) (j := 1) (by decide) betaChi_pos x
  norm_num only [show (2 : ℕ+).val = 2 by rfl, Nat.cast_ofNat] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Velocity
end
