module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Return.Pair
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Bound
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Window.Induction
import Mathlib.Tactic.Linarith

/-! The remote one-leg bound needs only the inner charge record.
The two-leg prices are supplied separately, with their original scale L. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling Scaling.Collision Split Filter QFTInfra.Foundation
open Fusion (Slope)
open Critical (slidingConstant)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

theorem Record.mono {ρ : Slope} {C K : ℝ} {i : ℕ} (h : Record ρ ν C i)
    (hν : IsFreeBoundaryState betaChi ν) (hk : C ≤ K) : Record ρ ν K i :=
  ⟨Growth.Return.enlarge h.inner (Threshold.boxSum_pos hν _) hk,
    Growth.Return.enlarge h.localCharge (Qualification.amplitude_pos hν _) hk⟩

theorem frame (h : Magnetic ν S z μ Δ) (ρ : Slope) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {i j : ℕ} {x t : Site} {L : ℝ},
      i + 8 ≤ j → Record ρ ν C i → 0 < L → Remote j x →
      (∀ q ∈ box (4 * 2 ^ i), U ν x t q q ≤ C * L * rate ν i) →
      (∀ q ∈ box (4 * 2 ^ i), ∀ w ∈ box (4 * 2 ^ i), U ν x t q w ≤ C * L) →
      Frame ρ ν K i j x t L := by
  obtain ⟨c,D,hc,_,hd⟩ := Split.pair h
  obtain ⟨Z,hZ,hz⟩ := NearLeg.control h.free (ρ := ρ.val)
    (zero_le_one.trans ρ.property.1.le) (ρ.property.2.trans (by norm_num))
  obtain ⟨K,hCK,h₁,h₂,h₃⟩ := ((eventually_ge_atTop C).and
    ((eventually_ge_atTop c⁻¹).and ((eventually_ge_atTop D).and
      (eventually_ge_atTop (Z * slidingConstant))))).exists
  have hK := hC.trans hCK
  have hinv : K⁻¹ ≤ c := by
    simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hc) h₁
  refine ⟨K,hK,fun {i j x t L} hj hr hL hx hq hw => ?_⟩
  have ha := (mass_pos h.free j).le
  obtain ⟨_,_,hl,hu⟩ := hd j
  refine ⟨hj,hr.mono h.free hCK,hL,hx,?_,?_,?_,?_,?_⟩
  · intro q hmem
    rw [div_eq_mul_inv,mul_comm]
    exact (mul_le_mul_of_nonneg_right hinv ha).trans
      (hl _ (by linarith only [(band hj hx hmem).2,norm_nonneg (x - q)]))
  · intro q hmem
    exact (hu _ (band hj hx hmem).1).trans (mul_le_mul_of_nonneg_right h₂ ha)
  · intro q hmem k hk p hp
    have hn := (band hj hx hmem).1
    have hf := (pow_le_pow_right₀ one_le_two (show k ≤ j by omega)).trans hn
    rw [dist_eq_norm] at hp
    rw [U,Bridge.fourPoint_comm_right,NearLeg.Mirror.center h.free]
    refine (hz k _ _ hp hf).trans (mul_le_mul_of_nonneg_right ?_ (NearLeg.width_pos h.free _ _).le)
    have hr' : 0 < (2 : ℕ) ^ j := by positivity
    refine (mul_le_mul_of_nonneg_left (Long.Outward.outer_density h.free hr'
      (x := x - q) (by simpa using hn)) (zero_le_one.trans hZ)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₃ ha
  · exact fun q hmem => (hq q hmem).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCK hL.le) (rate_pos h.free i).le)
  · exact fun q hmem w hw' => (hw q hmem w hw').trans (mul_le_mul_of_nonneg_right hCK hL.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
