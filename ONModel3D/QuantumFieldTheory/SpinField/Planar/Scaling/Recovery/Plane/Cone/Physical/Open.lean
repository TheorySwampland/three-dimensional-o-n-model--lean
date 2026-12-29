module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Physical.Reach
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Light.Plane (Hilbert nested_le time)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "τ" => time hν (nested_le U hW) ht
local notation "L" => shift hν hW ht

/-- If a heated reading vanishes near one spatial point, it vanishes at
every spatial point. -/
theorem read_open {s : ℝ} (hs : 0 < s) (x : H) (f : H →L[ℂ] ℂ) (y : ℂ)
    (h : ∀ᶠ u in 𝓝 y, f (L u (τ ((s : ℂ)*Complex.I) x)) = 0)
    (v : ℂ) : f (L v (τ ((s : ℂ)*Complex.I) x)) = 0 := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp h
  let M := max (2*‖v-y‖/r) (8388608*‖v-y‖/s)
  obtain ⟨n,hn⟩ := exists_nat_ge M
  let N := n+1
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hlarge : M < (N : ℝ) := hn.trans_lt (by
    simp only [N,Nat.cast_add,Nat.cast_one]
    exact lt_add_of_pos_right _ zero_lt_one)
  let d : ℂ := (N : ℝ)⁻¹ • (v-y)
  have hnorm : ‖d‖ = ‖v-y‖ / (N : ℝ) := by
    dsimp only [d]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hN),div_eq_inv_mul]
  have hsmall : 2*‖d‖ < r := by
    rw [hnorm,← mul_div_assoc]
    apply (div_lt_iff₀ hN).mpr
    have hh := (div_lt_iff₀ hr).mp ((le_max_left _ _).trans_lt hlarge)
    rwa [mul_comm (N : ℝ)] at hh
  have hsize : 8388608 * ‖-d‖ ≤ s := by
    rw [norm_neg,hnorm,← mul_div_assoc]
    apply (div_le_iff₀ hN).mpr
    have hh := (div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hlarge)
    rw [mul_comm (N : ℝ)] at hh
    exact hh.le
  let G (u : ℝ) := f (L (y+u • d) (τ ((s : ℂ)*Complex.I) x))
  have hz (m : ℕ) (u : ℝ) (hl : (m : ℝ)-2 ≤ u) (hu : u ≤ m) : G u = 0 := by
    induction m generalizing u with
    | zero =>
      simp only [Nat.cast_zero,zero_sub] at hl hu
      apply hball
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hl,hu.trans zero_le_two⟩)
        (norm_nonneg d)).trans_lt hsmall
    | succ m ih =>
      rw [Nat.cast_succ] at hl hu
      by_cases hle : u ≤ m
      · exact ih u (by linarith only [hl]) hle
      refine read_step hν hW ht hs x f (y+u • d) (-d) hsize fun q hq hq' => ?_
      have he : y+u • d+q • (-d) = y+(u-q) • d := by
        rw [sub_smul,smul_neg]
        abel
      rw [he]
      exact ih (u-q) (by linarith only [hle,hq']) (by linarith only [hu,hq])
  have he : (N : ℝ) • d = v-y := by
    dsimp only [d]
    rw [smul_smul,mul_inv_cancel₀ hN.ne',one_smul]
  have hfinal := hz N N (sub_le_self _ zero_le_two) le_rfl
  have hv : y+(N : ℝ) • d = v := by rw [he]; abel
  dsimp only [G] at hfinal
  rwa [hv] at hfinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
