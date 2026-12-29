module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin.Window
import Mathlib.Tactic.Abel

/-! Separate the discrete unit-mass correction from the actual displacement.
Nonnegative weights keep the full prediction cost linear in the mesh width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p f : RealTest}
    {a b C ε : ℝ} {n : ℕ} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}

theorem error (hS : IsRawField S) (hf : IsUnitBumpAt f 0 b)
    (hn : 0 < n) (c : Fin 2) {r l : ℕ}
    (hl : l = ⌊b * (n:ℝ)⌋₊)
    (h₀ : prediction (spin ν S p n hn c) r ≤ C)
    (h₁ : ∀ x ∈ box l, prediction (spin ν S p n hn c -
      (probeUnit ν S p (reciprocal n hn)).val • field x c) r ≤ ε) :
    prediction (spin ν S p n hn c - window ν S p n hn f c) r ≤
      |1 - mass f (reciprocal n hn)| * C + mass f (reciprocal n hn) * ε := by
  subst l
  let δ := reciprocal n hn
  let X := spin ν S p n hn c
  let V (x : Site) := X - (probeUnit ν S p δ).val • field x c
  let W (x : Site) := weight f δ x • V x
  let Λ := box ⌊b * (n:ℝ)⌋₊
  have hx : IsBoundedObservable X := bounded_spin ν S p hn c
  have hw (x) : IsBoundedObservable (W x) :=
    (hx.sub ((coordinate_bounded x c).smul _)).smul _
  have he : X - window ν S p n hn f c =
      (1 - mass f δ) • X + ∑ x ∈ Λ, W x := by
    rw [window_eq hS hf hn, mass_eq hf hn]
    simp only [W,V,smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,sub_smul,one_smul]
    abel
  rw [show spin ν S p n hn c = X from rfl,he]
  refine (prediction_add_le (hx.smul _) (.finsetSum W hw Λ) r).trans (add_le_add ?_ ?_)
  · rw [prediction_smul]
    exact mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)
  apply (prediction_finsetSum_le r W hw Λ).trans
  rw [mass_eq hf hn, Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx' => ?_
  dsimp only [W]
  rw [prediction_smul, abs_of_nonneg (weight_nonneg hf _ x)]
  exact mul_le_mul_of_nonneg_left (h₁ x hx') (weight_nonneg hf _ x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
