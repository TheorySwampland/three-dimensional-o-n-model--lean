module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Radius
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
import Mathlib.Tactic.Linarith

/-! Evaluate the Gaussian stress on the true temperature row.
The rounded report schedule fits inside every fixed positive
physical radius. Its trace, internal symmetry and continuity are
exact properties before the magnetic scaling limit is taken. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Contact (ScalarTest innerRadius)

theorem test (ν : Grid.Law) {k : ℕ} (hk : 4 ≤ (k:ℝ)) (D : ℝ)
    {ℓ M : ℝ} (hℓ : 0 < ℓ) (hM : 1 ≤ M) (i j : Fin 3) :
    ScalarTest (box (Grid.Net.reach ℓ M))
      (fun σ => Grid.gaussian ν k hk D ℓ M σ i j) := by
  have hk' : 1 ≤ (k:ℝ) := by linarith only [hk]
  let W := Grid.Window.standard k hk
  let H := Grid.heights k D
  obtain ⟨_,hB,h⟩ := valid W ν H ℓ hk' hM
  exact plan_test h one_pos hB hM (by positivity : 0 < (k:ℝ)^3) hℓ
    (roots W ν H ℓ hk' hM) i j

structure Design where
  k : ℕ
  hk : 4 ≤ (k:ℝ)
  height : ℝ
  α : ℝ
  κ : ℝ
  A : ℝ
  hα : 0 < α
  hκ : 0 < κ
  hδ : (1 / 200 : ℝ) * (α / 20) * κ < 1
  hA : 0 ≤ A

namespace Design

variable (d : Design)

def pitch (a : Spacing) := length (reportScale d.α d.κ) (meshRadius a)

def cutoff (a : Spacing) := depth d.A (reportScale d.α d.κ (meshRadius a))

def amount (b : Length.Band) (a : Spacing) : Table :=
  fun i j σ => Grid.gaussian (XY.freeState b) d.k d.hk d.height (d.pitch a) (d.cutoff a) σ i j

def table (b : Length.Band) (a _z : Spacing) : Table :=
  fun i j σ => (a.val^3)⁻¹ * d.amount b a i j σ

theorem amount_test (b : Length.Band) (a : Spacing) (i j : Fin 3) :
    ScalarTest (box (Grid.Net.reach (d.pitch a) (d.cutoff a))) (d.amount b a i j) := by
  refine test (XY.freeState b) d.hk d.height ?_ ?_ i j
  · exact mul_pos (Nat.cast_pos.mpr (meshRadius_pos _)) (reportScale_pos _ _ _)
  unfold cutoff depth
  rw [reportScale_log]
  exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) d.hA

theorem trace (b : Length.Band) (a z : Spacing) (σ : Ω) :
    ∑ i, d.table b a z i i σ = 0 := by
  simp only [table,amount,← Finset.mul_sum]
  exact mul_eq_zero_of_right _ (Grid.gaussian_traceless (XY.freeState b) d.hk d.height (d.pitch a) (d.cutoff a) σ)

theorem support {a : ℕ → Spacing} (ha : Vanishing a) {s : ℝ} (hs : 0 < s) :
    ∀ᶠ k in atTop, Grid.Net.reach (d.pitch (a k)) (d.cutoff (a k)) ≤ innerRadius (a k) s := by
  have hh := reportScale_bound d.hα d.hκ
  have ht := tendsto_reportScale_length d.hα d.hκ d.hδ
  have hu := hh.radius_fits (by norm_num : (0:ℝ) < 102) d.hA ht 1
    (show 0 < s/8 by positivity)
  filter_upwards [(meshRadius_tendsto ha).eventually hu,
    Tendsto.eventually_le_const zero_lt_one ha] with k hk hk'
  rw [one_mul] at hk
  refine hk.trans (Nat.floor_mono ?_)
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 8) (a k).property)]
  have hh' := mul_le_mul_of_nonneg_left (meshRadius_mul_le_one hk') hs.le
  linarith only [hh']

theorem tests (b : ℕ → Length.Band) {a : ℕ → Spacing} (z : ℕ → Spacing)
    (ha : Vanishing a) :
    ∀ᶠ k in atTop, ∀ i j, ScalarTest (box (innerRadius (a k) 1))
      (d.table (b k) (a k) (z k) i j) := by
  filter_upwards [d.support ha one_pos] with k hk i j
  have hw := d.amount_test (b k) (a k) i j
  refine ⟨continuous_const.mul hw.continuous,fun O σ => congrArg
    (fun x => ((a k).val^3)⁻¹ * x) (hw.invariant O σ),?_⟩
  intro σ τ h
  exact congrArg (fun x => ((a k).val^3)⁻¹ * x)
    (hw.support.mono (Finset.coe_subset.mpr (Cut.box_subset hk)) h)

end Design
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
end
