module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Line
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Residence.Swap

/-! Exchange the two charge groups and translate the remote box back
to the origin. The local error is then counted once for each ordered
pair of sites in that box. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box

open NonGaussian Scaling.Collision Split Triple
open Fusion (Slope)

variable {ν : State} {ρ : Slope} {H K δ C ε : ℝ} {i k j : ℕ} {s : Site} {Y : Finset Site}

private theorem shift_window (hν : IsFreeBoundaryState betaChi ν) (k : ℕ) (s : Site)
    (Y : Finset Site) :
    (∑ y ∈ Y, window ν k (y-s) (y-s)) =
      ∑ x ∈ region k, ∑ t ∈ region k, ∑ y ∈ Y, U ν (x+s) (t+s) y y := by
  unfold window
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [U, Bridge.fourPoint_swap, StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  simpa only [sub_add_cancel] using
    (Residence.fourPoint_translate (β := betaChi) x t (y-s) (y-s) s).symm

theorem sum (hν : IsFreeBoundaryState betaChi ν) (hr : Ready ρ ν H K)
    (hp : Pay ρ ν K δ C ε i Y) (hi : i+8 ≤ j) (hk : k+8 ≤ j) (h : Record ρ ν H i)
    (hs : Span j s) : Summed ν i k j s Y C ε := by
  rw [Summed, shift_window hν]
  calc
    _ = ∑ x ∈ region k, ∑ t ∈ region k,
        vol i * (∑ y ∈ Y, U ν (x+s) (t+s) y y) := by simp only [Finset.mul_sum]
    _ ≤ ∑ x ∈ region k, ∑ t ∈ region k, rate ν i *
        (C * window ν i (x+s) (t+s) + ε * (vol i)^2 * cost ν i k j) :=
      Finset.sum_le_sum fun _ hx => Finset.sum_le_sum fun _ ht =>
        hp.2.2 (hr.second hi hk h (remote hk hs hx) (remote hk hs ht) (close hx ht))
    _ = _ := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        nsmul_eq_mul, sample, sq]
      ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Box
