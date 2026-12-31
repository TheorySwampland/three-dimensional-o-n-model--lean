module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Interpolation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A polynomially priced approximation modulo translations becomes
a genuine weighted representative after a small loss of exponent.
The primitive price is allowed to depend on the requested order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Finset Filter Reference
open Meet.Reading (Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays canon summed_scale summed_sum)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average average_apply average_carry
  average_input zeroMean decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Update (Layers Invariant)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {hh : Homogeneous p} {β : Group3 →* Equiv.Perm A}
    {m k n : ℕ} {K : Channel (width m) A} {b d D E B : ℝ} {H G : Layers A}
    {X Y Z : Hilbert p}

open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts flowCost)
open Chain.Scale.Report.Gain.Carrier.Tier (Slim)
open Chain.Scale.Report.Gain.Carrier.Contact (summed_canon)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Meet (PositiveScale)
open Real (exp)

variable {I : Type} {l : Filter I} {y : I → ℝ}

theorem allowance (hy : PositiveScale l y) (d : ℝ) (hD : 0 < D) (u : ℕ) :
    ∀ᶠ s in l,
      let z := y s^(-(u:ℝ))
      let w := y s^(-((u+1:ℕ):ℝ))
      D + flowCost d z ≤ w ∧ y s^2 ≤ w ∧ z*exp d*(1-exp (-(d/2)))⁻¹ ≤ w := by
  have hu : -((u+1:ℕ):ℝ) < -(u:ℝ) := by push_cast; linarith only
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,
    absorb hy hu (D + flowCost d 1),absorb hy hu (exp d*(1-exp (-(d/2)))⁻¹)]
    with s hp hs hf ht z w
  have hz : 1 ≤ z := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hs
    (neg_nonpos.mpr (Nat.cast_nonneg _))
  refine ⟨?_,?_,?_⟩
  · rw [add_mul] at hf
    rw [show flowCost d z = flowCost d 1 * z by unfold flowCost; ring]
    exact (add_le_add (le_mul_of_one_le_right hD.le hz) le_rfl).trans hf
  · exact (pow_le_one₀ hp.le hs).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hs
      (neg_nonpos.mpr (Nat.cast_nonneg _)))
  rw [mul_assoc,mul_comm]
  exact ht

theorem remove (hy : PositiveScale l y) (hd : 0 < d) (hD : 0 < D) (u : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ s in l,
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} {hp : ∀ S x, 0 < entries p S x} {hh : Homogeneous p}
      {X Y : Hilbert p} {k : ℕ}, 1 ≤ k →
      Slim hp (2*k) d D (X-Y) →
      ApproxShifts hh hp (2*k) d (y s^(-(u:ℝ))) (y s^2) (X-Y) →
      Rep hh k c (y s^((15:ℝ)/8)/2) (d/2) (y s^(-((u+1:ℕ):ℝ))) (X-Y) := by
  obtain ⟨c,hc,C,_,h⟩ := smooth_canon hd
    (by norm_num : (31:ℝ)/16 < 2) ((u+1:ℕ):ℝ)
  refine ⟨c,hc,?_⟩
  filter_upwards [hy.pos,hy.zero.eventually_le_const one_pos,allowance hy d hD u,
    absorb hy (show (15:ℝ)/8 < 31/16 by norm_num) (2*C)]
    with s hp hs hr hC A _ _ _ p hq hh X Y k hk ht ha
  obtain ⟨Z,hZ,hz,hshift⟩ := ha.remove hk hd ht hr.1 hr.2.1 hr.2.2
  have hu := h hp hs (by omega : 1 ≤ 2*k) hZ (by rw [Real.rpow_two]; exact hz)
  rw [← summed_canon hq hk hc hu] at hshift
  refine ⟨_,hu.mono le_rfl le_rfl (by linarith only [hC]),?_⟩
  rwa [← sub_add_eq_sub_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
