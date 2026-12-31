module

import Mathlib.Algebra.Ring.GeomSum

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Trace

/-! Two positive scale characters in a stationary Taylor quotient agree on an entire integer lattice when they agree at any nonzero power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print


open Finset MvPowerSeries
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read residue_read read_surjective)
open Letter.Period.Separated (residue project project_surjective residue_project)
open Network.Flow.Mark (Trace)
open scoped Classical

variable {ι J : Type} [CommRing J] {D : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {χ ψ : ℝ → J} {x : ℝ}

local notation "Q₀" => Letter.Period.Separated.Quotient D M

structure Character (χ : ℝ → J) : Prop where
  one : χ 1 = 1
  mul : ∀ x > 0, ∀ y > 0, χ (x*y) = χ x * χ y

theorem Character.pow (h : Character χ) (hx : 0 < x) (n : ℕ) : χ (x^n) = χ x ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,h.one]
  | succ n ih => rw [pow_succ,pow_succ,h.mul _ (pow_pos hx _) _ hx,ih]

theorem Character.inv (h : Character χ) (hx : 0 < x) : χ x⁻¹ * χ x = 1 := by
  rw [← h.mul _ (inv_pos.mpr hx) _ hx,inv_mul_cancel₀ hx.ne',h.one]

theorem Character.zpow (h : Character χ) (g : Character ψ) (hx : 0 < x)
    (he : χ x = ψ x) (m : ℤ) : χ (x^m) = ψ (x^m) := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast,h.pow hx,g.pow hx,he]
  | negSucc n =>
    have hv : χ x⁻¹ = ψ x⁻¹ := by
      rw [← mul_one (χ x⁻¹),← g.inv hx,mul_left_comm,← he,h.inv hx,mul_one]
    rw [zpow_negSucc,← inv_pow,h.pow (inv_pos.mpr hx),g.pow (inv_pos.mpr hx),hv]

variable (hz : ∀ i, constantCoeff (D i) = 0)

theorem unit_of_residue {x : Q₀} (hx : residue hz x ≠ 0) : IsUnit x := by
  obtain ⟨y,rfl⟩ := project_surjective D M x
  obtain ⟨z,rfl⟩ := read_surjective D M y
  rw [residue_project,residue_read] at hx
  exact ((isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hx)).map
    (read D M)).map (Letter.Period.Separated.project D M)

theorem root_one {x : Q₀} {n : ℕ} (hn : n ≠ 0) (hx : x^n = 1)
    (he : residue hz x = 1) : x = 1 := by
  have hu : IsUnit (∑ j ∈ Finset.range n, x^j) := by
    apply unit_of_residue hz
    simp [map_sum,map_pow,he,hn]
  apply sub_eq_zero.mp
  exact hu.mul_left_cancel (by rw [geom_sum_mul,hx,sub_self]; exact (mul_zero (∑ j ∈ Finset.range n, x^j)).symm)

theorem Character.unique (h : Character χ) (g : Character ψ) (hx : 0 < x)
    {n : ℕ} (he : χ (x^n) = ψ (x^n))
    (heq : ∀ y : J, y^n = 1 → y = ψ x⁻¹ * χ x → y = 1) : χ x = ψ x := by
  have ha : ψ x⁻¹ * χ x = 1 := heq _ (by rw [mul_pow,← h.pow hx,he,g.pow hx,
    ← mul_pow,g.inv hx,one_pow]) rfl
  rw [← one_mul (χ x),← g.inv hx,mul_right_comm,ha,one_mul]

theorem character_lattice {χ ψ : ℝ → Letter.Period.Separated.Quotient D M}
    (h : Character χ) (g : Character ψ) (hx : 0 < x)
    (hr : residue hz (χ x) = residue hz (ψ x))
    {n : ℕ} (hn : n ≠ 0) (he : χ (x^n) = ψ (x^n)) (m : ℤ) : χ (x^m) = ψ (x^m) := by
  refine h.zpow g hx ?_ m
  refine h.unique g hx he ?_
  rintro _ hy rfl
  refine root_one hz hn hy ?_
  rw [map_mul,hr,← map_mul,g.inv hx,map_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end
