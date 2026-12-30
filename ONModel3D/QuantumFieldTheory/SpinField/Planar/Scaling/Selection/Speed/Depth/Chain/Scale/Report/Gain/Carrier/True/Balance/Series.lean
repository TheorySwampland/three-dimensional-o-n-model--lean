module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Flow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Moment.Cylinder
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sum exponentially decreasing local vectors over the radii. The
same bound holds for each tail after shifting its initial index. -/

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

def seriesCost (c C : ℝ) := C*(1-exp (-c))⁻¹

theorem seriesCost_nonneg (hc : 0 < c) (hC : 0 ≤ C) : 0 ≤ seriesCost c C :=
  mul_nonneg hC (inv_nonneg.mpr (sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc.le))))

theorem series_slim (hk : 2 ≤ k) (hc : 0 < c) (hC : 0 ≤ C) {Y : ℕ → Hilbert p}
    (hY : ∀ n : ℕ, Slim hp k d (C*exp (-(c*n))) (Y n)) :
    ∃ Z, HasSum Y Z ∧ Slim hp k d (seriesCost c C) Z ∧ ∀ n : ℕ,
      Slim hp k d (seriesCost c C*exp (-(c*n))) (Z - ∑ i ∈ range n, Y i) := by
  have hk' : 1 ≤ k := by omega
  have hq : exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc])
  have hsum := summable_geometric_of_lt_one (Real.exp_pos _).le hq
  have hs : Summable Y := by
    refine Summable.of_norm_bounded (hsum.mul_left C) fun n => ?_
    have he := (Meet.Reading.Orbit.Moment.two_le hk (hY n).whole.1).trans (hY n).whole.2
    simpa only [← Real.exp_natCast_mul,mul_neg,neg_mul,mul_comm (n:ℝ)] using he
  have he (n j : ℕ) : Slim hp k d (seriesCost c C*exp (-(c*n)))
      (∑ i ∈ range j, Y (n+i)) := by
    have h := Slim.sum hk' (range j) (X := fun i => Y (n+i)) (fun i _ => hY (n+i))
    refine h.mono le_rfl ?_
    have h₁ (i : ℕ) : C*exp (-(c*(↑(n+i):ℝ))) = C*exp (-(c*n))*exp (-c)^i := by
      rw [mul_assoc,← Real.exp_natCast_mul,← Real.exp_add]
      congr 2
      push_cast
      ring
    simp only [h₁,← mul_sum]
    have h₂ := hsum.sum_le_tsum (range j) (fun _ _ => by positivity)
    rw [tsum_geometric_of_lt_one (Real.exp_pos _).le hq] at h₂
    exact (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ C*exp (-(c*n)))).trans_eq
      (by unfold seriesCost; ring)
  have ht (n : ℕ) : Slim hp k d (seriesCost c C*exp (-(c*n)))
      ((∑' i, Y i) - ∑ i ∈ range n, Y i) := by
    have hv := (hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat n)).sub_const
      (∑ i ∈ range n, Y i)
    refine Slim.limit hk' hv (.of_forall fun j => ?_)
    change Slim hp k d _ ((∑ i ∈ range (j+n), Y i) - _)
    rw [add_comm j n,sum_range_add,add_sub_cancel_left]
    exact he n j
  exact ⟨_,hs.hasSum,by simpa using ht 0,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
