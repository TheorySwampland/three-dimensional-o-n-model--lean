module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis.Point

/-! The same far site is kept for every summand of the first
moment. The reserve in the induction is only spent inside the
smaller separated-charge estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.NearLeg Bridge Bridge.Arm
open NonGaussian.Threshold (axial)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Return (Active)
open Scaling.Thermal.Length.Ratio.Window (width_pos local_estimate)
open Scaling.Thermal.Length.Ratio.Window (fourPoint_shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {i D R m : ℕ}
    {u v : Site} {ρ K Z : ℝ}

theorem step (hν : Active ν) (hi : 5 ≤ i) (hK : 0 < K)
    (hfirst : ∀ {j : ℕ} {S : Finset Site} {b : Site} {H Y : ℝ},
      S ⊆ box (2^j) → 0 < H → twoPoint ν b ≤ H → 1 ≤ Y → Input ν ρ j b S (Y*H) →
      ∑ x ∈ S, visitMoment ν x b ≤ K * Y^(1/(m:ℝ)) * ((2:ℝ)^j)^3 * width ν ρ j * H)
    (hZ : 1 ≤ Z) (ih : ∀ j < i, Estimate ν ρ R j Z)
    (hd : 8*(R:ℝ) + 64*(2:ℝ)^i ≤ D)
    (hu : (2:ℝ)^i ≤ ‖u‖) (hv : Directed D v) :
    fourPoint ν 0 0 u v ≤ (32 * 32^ρ + (32^3*K) * Z^(1/(m:ℝ))) *
      axial ν R * width ν ρ i := by
  have hv' : (D:ℝ) ≤ ‖v‖ := by
    have ht := (le_abs_self (v 0:ℝ)).trans (abs_coord v 0)
    rw [hv.1, Int.cast_natCast] at ht
    exact ht
  have hi' : 0 < (2:ℝ)^i := by positivity
  have hd' : 64*(2:ℝ)^i ≤ D := by linarith only [hd,Nat.cast_nonneg (α := ℝ) R]
  have hR : 8 * (R:ℝ) ≤ D := by linarith only [hd,hi']
  obtain ⟨S,hS,hs⟩ := points hi hd'
  have he (y : Site) (hy : y ∈ S) :
      fourPoint ν 0 0 u v - 4 * debit ν ρ i R ≤ visitMoment ν y v := by
    obtain ⟨hy',hj⟩ := hs y hy
    obtain ⟨z,hz⟩ := hj v
    have ht := inward hν hi hu hy' (by linarith only [hv',norm_nonneg v]) hR ρ
    have hm := move hν hi hR hd' ρ hy' hv z
    rw [hz, fourPoint_comm_right ν 0 0 (v-y), fourPoint_shift hν (-y) 0 (v-y),
      zero_sub, neg_neg, sub_neg_eq_add, sub_add_cancel] at hm
    linarith only [ht,hm]

  have hsub : S ⊆ box (2^i) := by
    intro x hx
    rw [Critical.mem_box_norm,Nat.cast_pow,Nat.cast_two]
    linarith only [(hs x hx).1.2,hi']
  have hp := hν.axial_pos R
  have hw := width_pos hν ρ i
  have hZ' := zero_lt_one.trans_le hZ
  have hi₀ := input hν hZ ih (hd.trans hv') (fun x hx => (hs x hx).1)
  have hh := (Finset.sum_le_sum (s := S) he).trans
    (hfirst hsub hp (price hν hR (by linarith only [hv', norm_nonneg v])) hZ hi₀)
  rw [Finset.sum_const, nsmul_eq_mul] at hh
  have hs' : 0 < (S.card:ℝ) := pos_of_mul_pos_right
    (lt_of_lt_of_le (pow_pos hi' 3) hS) (by norm_num)
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS
      (by positivity : 0 ≤ K * Z^(1/(m:ℝ)))) hw.le) hp.le
  apply le_of_mul_le_mul_left _ hs'
  unfold debit at hh
  linarith only [hh,hg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Axis
