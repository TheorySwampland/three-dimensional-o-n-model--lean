module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from finite differences to a single sum of unit
translation differences, keeping the exponential approximation error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset Filter MeasureTheory Reference
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Meet.Restart.Layer (translate)
open Tier (Slim lo)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {hh : Homogeneous p}
    {X Y Z : Hilbert p} {k m n N : ℕ} {d D c C M : ℝ}

open Critical.Cut (box_subset)

variable {B : ↥(box 1) → Hilbert p} {R : Site → Hilbert p}

def flowCost (d D : ℝ) :=
  Fintype.card ↥(box 1) * (2*(1-exp (-d))⁻¹*exp d*D + D)

theorem flow_slim (hh : Homogeneous p) (hk : 2 ≤ k) (hd : 0 < d)
    (hB : ∀ u, Slim hp k d D (B u)) : Slim hp k d (flowCost d D) (flow hh B) := by
  have hk' : 1 ≤ k := by omega
  have hf := Slim.sum hk' univ (fun u _ =>
    ((hB u).translate hh hk hd u.property).add hk' ((hB u).neg hk'))
  simpa only [flowCost,flow,sum_const,card_univ,nsmul_eq_mul,Nat.cast_one,mul_one,
    sub_eq_add_neg] using hf

omit [Fintype A] [MeasurableSingletonClass A] in
theorem flow_sum (hh : Homogeneous p) (B : ℕ → ↥(box 1) → Hilbert p) (N : ℕ) :
    flow hh (fun u => ∑ i ∈ range N, B i u) = ∑ i ∈ range N, flow hh (B i) := by
  simp only [flow,map_sum,← sum_sub_distrib]
  rw [sum_comm]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem flow_sub (hh : Homogeneous p) (B C : ↥(box 1) → Hilbert p) :
    flow hh B - flow hh C = flow hh (fun u => B u - C u) := by
  rw [flow,flow,flow,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [map_sub,sub_sub_sub_comm]

theorem accumulate (hh : Homogeneous p) (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C)
    {X : ℕ → Hilbert p} (h₀ : X 0 = 0)
    (h : ∀ n : ℕ, ∃ B : ↥(box 1) → Hilbert p, (∀ u, Slim hp k d (C*exp (-(c*n))) (B u)) ∧
      X (n+1) - X n = flow hh B) :
    ∃ B : ↥(box 1) → Hilbert p, (∀ u, Slim hp k d (seriesCost c C) (B u)) ∧
      ∀ n : ℕ, NormLE p k (Fintype.card ↥(box 1) * (2*seriesCost c C) * exp (-(c*n)))
        (flow hh B - X n) := by
  choose T ht he using h
  choose B hsum hb ht' using fun u => series_slim hk hc hC (Y := fun i => T i u) (fun n => ht n u)
  refine ⟨B,hb,fun n => ?_⟩
  have hx : X n = flow hh (fun u => ∑ i ∈ range n, T i u) := by
    rw [flow_sum]
    simp only [← he,sum_range_sub,h₀,sub_zero]
  rw [hx,flow_sub,flow]
  let E := seriesCost c C*exp (-(c*n))
  have hnorm (u : ↥(box 1)) : NormLE p k E (B u - ∑ i ∈ range n, T i u) := (ht' u n).whole
  have ha := NormLE.sum univ (show 1 ≤ k by omega) (fun u _ =>
    NormLE.sub ((hnorm u).shift hh u.val) (hnorm u) (by omega))
  refine ha.mono ?_
  rw [card_univ]
  unfold E
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
