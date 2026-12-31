module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Orbit
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! Coordinatewise completeness suffices on the half-infinite
tower. The error in every coordinate has a geometric estimate
with the same ratio, even at a finite stopping level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

variable {d : Data E U} {init : U → E} {step : ℕ → E → E} {mask : ℕ → Bool}
    {x y z : State E U} {ρ θ ε δ : ℝ}

theorem halves (a : ℝ) : Tendsto (fun n : ℕ => a/2^n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

omit [NormedSpace ℝ E] [NormedSpace ℝ U] in
theorem Close.exact {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (h : ∀ n, Close ρ θ (u n) x y) : x = y := by
  have hv : x.v = y.v := sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto hu (.of_forall fun n => (h n).start)))
  have hq : x.low = y.low := by
    funext j
    have ht := (hu.mul_const (θ^j)).const_mul ρ
    rw [zero_mul,mul_zero] at ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (ge_of_tendsto ht (.of_forall fun n => (h n).low j)))
  have he : x.high = y.high := by
    funext j
    have ht := hu.mul_const (θ^j)
    rw [zero_mul] at ht
    exact sub_eq_zero.mp (norm_le_zero_iff.mp
      (ge_of_tendsto ht (.of_forall fun n => (h n).high j)))
  cases x
  cases y
  simp_all only

private theorem coord {V : Type*} [NormedAddCommGroup V] [CompleteSpace V] (f : ℕ → V)
    (c : ℝ) (h : ∀ n, ‖f n - f (n+1)‖ ≤ c/2/2^n) :
    ∃ z, Tendsto f atTop (𝓝 z) ∧ ∀ n, ‖f n - z‖ ≤ c/2^n := by
  have hh : ∀ n, dist (f n) (f (n+1)) ≤ c/2/2^n := by simpa only [dist_eq_norm] using h
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (C := c) hh)
  refine ⟨z,hz,fun n => ?_⟩
  rw [← dist_eq_norm]
  exact dist_le_of_le_geometric_two_of_tendsto (C := c) hh hz n

structure Solution (d : Data E U) (init : U → E) (step : ℕ → E → E) (mask : ℕ → Bool)
    (ρ θ a : ℝ) (x : State E U) : Prop where
  small : Close ρ θ a x 0
  valid : d.Valid x
  fixed : d.sweep init step mask x = x
  error : ∀ n, Close ρ θ (a/2^n) (d.iter init step mask n) x

namespace Trial

local notation "σ" => slack b D γ
local notation "τ" => rate b D γ
variable (h : Trial M C b D γ r a d init step)
include h

omit h in
theorem unique (hx : Solution d init step mask σ τ a x) (hy : Solution d init step mask σ τ a y) :
    x = y := by
  have hu := (halves a).add (halves a)
  rw [add_zero] at hu
  exact Close.exact hu fun n =>
    (hx.error n).symm.add (hy.error n)

variable [CompleteSpace E] [CompleteSpace U]

theorem solve (mask : ℕ → Bool) : ∃ x, Solution d init step mask σ τ a x := by
  let f := d.iter init step mask
  obtain ⟨v,_,hv⟩ := coord (fun n => (f n).v) a (fun n => (h.increment mask n).start)
  choose q _hq hq' using fun j => coord (fun n => (f n).low j) (σ*(a*τ^j)) (fun n =>
    ((h.increment mask n).low j).trans_eq (by ring))
  choose e he he' using fun j => coord (fun n => (f n).high j) (a*τ^j) (fun n =>
    ((h.increment mask n).high j).trans_eq (by ring))
  let x : State E U := ⟨v,q,e⟩
  have herr (n : ℕ) : Close σ τ (a/2^n) (f n) x :=
    ⟨hv n,fun j => (hq' j n).trans_eq (by ring),fun j => (he' j n).trans_eq (by ring)⟩
  have hsmall : Close σ τ a x 0 := by
    simpa only [pow_zero,div_one,Data.iter,f] using (herr 0).symm
  have hv' : d.Valid x := by
    intro j
    exact tendsto_nhds_unique (((d.Q j).continuous.tendsto (e j)).comp (he j))
      (tendsto_const_nhds.congr fun n => ((h.iter mask n).2 j).symm)
  refine ⟨x,hsmall,hv',?_,herr⟩
  have hu := ((halves a).div_const 2).add ((halves a).comp (tendsto_add_atTop_nat 1))
  rw [zero_div,add_zero] at hu
  refine Close.exact (ρ := σ) (θ := τ) hu fun n => ?_
  have hstep := contract h.scale h.bounds h.regular h.room hsmall (h.iter mask n).1
    hv' (h.iter mask n).2 (herr n).symm mask
  exact hstep.add (herr (n+1))

end Trial
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
