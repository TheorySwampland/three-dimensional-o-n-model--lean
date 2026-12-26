module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Small
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Wick
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

/-! A single constant bounds separated pairs at every relative
width. Each width above half the separation absorbs a fixed cost,
so one narrow pair uses the one-sided estimate and two wide pairs
use the two Wick pairings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation
open Quad (d d_nonneg)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {r A C : ℝ} {P : Pair}

private theorem width_power (hα : 0 < α) (hr : 0 < r) (hp : r/2 ≤ width P) :
    (1/2:ℝ)^α ≤ (width P/r)^α := by
  exact Real.rpow_le_rpow (by norm_num) ((le_div_iff₀ hr).mpr (by linarith only [hp])) hα.le

private theorem wide (h : Quad.Data ν S z μ Δ α) (hA : 0 < A) (hs : Quad.Single ν z Δ α A)
    (hC : 0 ≤ C) (ha : A ≤ C * (1/2:ℝ)^α) (hb : 2 ≤ C * (1/2:ℝ)^α * (1/2:ℝ)^α)
    (hr : 0 < r) {P Q : Pair} (hc : Clear r P Q) (hQ : r/2 ≤ width Q) :
    Quad.F ν z P.1 P.2 Q.1 Q.2 ≤ C * (green Δ r)^2 * (width P/r)^α * (width Q/r)^α := by
  have hΔ : 0 < Δ := by linarith only [h.lower]
  have pair {x y u v : Point 2} (hu : r ≤ d x u) (hv : r ≤ d y v) :
      powerKernel Δ x u * powerKernel Δ y v ≤ (green Δ r)^2 := by
    rw [sq]
    exact mul_le_mul (power_le hΔ hr hu) (power_le hΔ hr hv)
      (powerKernel_pos Δ (Quad.away hr hv)).le (green_pos Δ hr).le
  have hp : 0 ≤ (width P/r)^α := Real.rpow_nonneg (div_nonneg (d_nonneg ..) hr.le) _
  have hq := width_power h.pos hr hQ
  rcases le_total (width P) (r/2) with hP | hP
  · have hscale := ha.trans (mul_le_mul_of_nonneg_left hq hC)
    refine (hs hr hP hc.1 hc.2.1).trans ?_
    refine (mul_le_mul_of_nonneg_left (pair hc.1 hc.2.1) (mul_nonneg hA.le hp)).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscale hp)
      (sq_nonneg _)).trans_eq (by ring)
  · have hscale := hb.trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (width_power h.pos hr hP) hC) hq
      (by positivity) (mul_nonneg hC hp))
    refine (Quad.wick h (hc.cross hr)).trans ((add_le_add
      (pair hc.1 hc.2.2.2) (pair hc.2.1 hc.2.2.1)).trans ?_)
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right hscale (sq_nonneg _)).trans_eq (by ring)

theorem book (h : Quad.Data ν S z μ Δ α) : ∃ C : ℝ, Book ν z Δ α C := by
  obtain ⟨A,hA,hs⟩ := Quad.single h
  obtain ⟨B,_,hd⟩ := small h
  let t := (1/2 : ℝ)^α
  have ht : 0 < t := by unfold t; positivity
  let C := max 1 (max A (max B (max (A/t) (2/t/t))))
  have hC : 1 ≤ C := le_max_left ..
  have hAC : A ≤ C := by simp [C,le_max_iff]
  have hBC : B ≤ C := by simp [C,le_max_iff]
  have ha : A ≤ C*t := (div_le_iff₀ ht).mp (by simp [C,le_max_iff])
  have hb : 2 ≤ C*t*t := (div_le_iff₀ ht).mp ((div_le_iff₀ ht).mp (by simp [C,le_max_iff]))
  refine ⟨C,hC,?_,?_⟩
  · intro r hr x y u v hw hu hv
    exact (hs hr hw hu hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hAC (Real.rpow_nonneg (div_nonneg (d_nonneg ..) hr.le) _))
      (mul_nonneg (powerKernel_pos Δ (Quad.away hr hu)).le
        (powerKernel_pos Δ (Quad.away hr hv)).le))
  · intro r hr P Q hc
    have hw {X Y : Pair} (hxy : Clear r X Y) := wide h hA hs (zero_le_one.trans hC) ha hb hr hxy
    rcases le_total (width Q) (r/2) with hQ | hQ
    · rcases le_total (width P) (r/2) with hP | hP
      · refine (hd hr hc hP hQ).trans ?_
        have hp : 0 ≤ width P := d_nonneg ..
        have hq : 0 ≤ width Q := d_nonneg ..
        gcongr
      · rw [Quad.swap h (hc.cross hr),mul_right_comm _ ((width P/r)^α)]
        exact hw hc.swap hP
    · exact hw hc hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
