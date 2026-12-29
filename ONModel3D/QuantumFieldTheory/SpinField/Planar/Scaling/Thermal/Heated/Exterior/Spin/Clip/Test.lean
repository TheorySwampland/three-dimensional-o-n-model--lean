module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Signal.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The central magnetic reading is a sum of two finite signed signals.
A bounded continuous clipping keeps exactly the same observation box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Recovery (location)
open scoped BoundedContinuousFunction
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}
    {a ε T : ℝ} {g : SpinTest 2} {n : ℕ}

def weightAt (g : SpinTest 2) (d : Spacing) (z : ℝ) (j : Fin 2) (x : Site) :=
  d.val ^ 3 * z * g (location d x) j

def reading (ν : Bond.State) (S : LatticeFamily) (p : RealTest)
    (n : ℕ) (hn : 0 < n) (g : SpinTest 2) : Observable :=
  fun σ => ((probeUnit ν S p (reciprocal n hn)).val • S (reciprocal n hn) σ) g

theorem outside_box (hg : ∀ x, a/2 ≤ ‖x‖ → g x = 0) (hn : 0 < n)
    (x : Site) (hx : x ∉ box ⌊a * (n:ℝ)⌋₊) :
    g (location (reciprocal n hn) x) = 0 := by
  apply hg
  by_contra! he
  apply hx
  refine mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_)
  intro i
  rw [Int.norm_eq_abs]
  have h : |(x i : ℝ)| < a * (n:ℝ) := by
    have hx' := (norm_le_pi_norm (location (reciprocal n hn) x) i).trans_lt he
    change ‖(n:ℝ)⁻¹ * (x i:ℝ)‖ < _ at hx'
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)),
      ← div_eq_inv_mul,div_lt_iff₀ (Nat.cast_pos.mpr hn)] at hx'
    linarith only [hx',abs_nonneg (x i:ℝ)]
  rw [← Int.cast_abs] at h
  have ht : |x i| < (⌊a * (n:ℝ)⌋₊:ℤ) + 1 := by
    exact_mod_cast h.trans (Nat.lt_floor_add_one _)
  exact_mod_cast Int.le_of_lt_add_one ht

theorem reading_eq (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (hg : ∀ x, a/2 ≤ ‖x‖ → g x = 0) (hn : 0 < n) :
    reading ν S p n hn g = fun σ => ∑ i : Fin 2, Signal.field (box ⌊a*(n:ℝ)⌋₊)
      (weightAt g (reciprocal n hn) (probeUnit ν S p (reciprocal n hn)).val i) i σ := by
  funext σ
  let d := reciprocal n hn
  have he := ((lattice_scaled hS (probeUnit ν S p)) d).2 σ g
  refine he.tsum_eq.symm.trans ?_
  rw [tsum_eq_sum (s := box ⌊a*(n:ℝ)⌋₊) ?_]
  · simp only [Signal.field,weightAt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [star_trivial,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring!
  intro x hx
  rw [show g (fun i => d.val * (x i : ℝ)) = 0 from outside_box hg hn x hx,
    inner_zero_left,mul_zero]

def clippedTest (hT : 0 < T) (g : SpinTest 2) : Bond.Test :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => trim T (ω g))
    (continuous_const.max (continuous_const.min (continuous_eval_const g))) T
    (fun _ => (Real.norm_eq_abs _).trans_le (trim_abs hT _))

theorem clipped_local (ν : Bond.State) (hS : IsRawField S) (p : RealTest)
    (hg : ∀ x, a/2 ≤ ‖x‖ → g x = 0) (hn : 0 < n) (hT : 0 < T) :
    Local ⌊a * (n:ℝ)⌋₊ (Bond.sample ν hS p (reciprocal n hn) (clippedTest hT g)) := by
  refine ⟨.of_continuous (Bond.sample ..).continuous,?_⟩
  intro σ τ he
  change trim T (reading ν S p n hn g σ) = trim T (reading ν S p n hn g τ)
  rw [reading_eq ν hS p hg hn]
  apply congrArg (trim T)
  refine Finset.sum_congr rfl (fun i _ => ?_)
  exact Signal.field_dependsOn _ _ _ fun x hx => he x
    (Critical.Cut.box_subset (le_max_right ..) hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Spin
end
