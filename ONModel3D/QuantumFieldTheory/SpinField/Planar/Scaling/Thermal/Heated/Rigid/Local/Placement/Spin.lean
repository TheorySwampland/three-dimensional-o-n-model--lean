module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Far.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Interpolate between the spin envelope and the first moment estimate for short
differences. The modulus is uniform throughout the mass window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open Detect (Row)
open Detect.Mesh.Root.Pulse.Far (envelope shell)
open Truncate (high)
open Length.Weak (level level_pos)

theorem spin_bounds :
    ∃ A > (0:ℝ), ∀ ε > (0:ℝ), ∃ θ > (0:ℝ), ∀ β μ, Row β μ →
      ∀ r l : ℕ, 1 ≤ l → 32*l ≤ r → (l:ℝ) ≤ θ*r → (r:ℝ) * m β ≤ 1 →
        ∀ u ∈ box l, ∀ j : Fin 2, high β 128 (field u j) r ≤ A * level β r ∧
          high β 128 (field 0 j - field u j) r ≤ ε * level β r := by
  obtain ⟨_,hη,_,hc,_,_,hg⟩ := Length.Remote.growth Current.bounded_twist
  obtain ⟨A,hA,ha⟩ := envelope Current.bounded_twist hη hc hg
  obtain ⟨B,hB,hb⟩ := shell Current.bounded_twist hA
  refine ⟨A,hA,fun ε hε => ⟨ε^128/((2*A)^127*B),by positivity,?_⟩⟩
  intro β μ hμ r l hl hr hθ hm u hu j
  have he := ha β μ hμ r hm
  have hr' : 1 ≤ r := by omega
  have hr₀ : (0:ℝ) < r := Nat.cast_pos.mpr hr'
  have hL : 0 < level β r := level_pos (Length.in_band hμ.band) hr'
  have hunit : unit μ r = level β r := by rw [hμ.state]; rfl
  have hh := he r l hr' le_rfl (by omega) u hu j
  have hd := he.difference hr' le_rfl (by omega) hu j
  have hf := hb β μ hμ r he r l hl hr le_rfl _ hu j
  rw [hunit] at hh hd hf
  constructor
  · refine le_of_pow_le_pow_left₀ (by decide : (128:ℕ) ≠ 0) (by positivity) ?_
    refine (Horizon.high_bound (by decide : 0 < 128) (continuous_field u j) hh).trans ?_
    exact (mul_le_mul_of_nonneg_left (Horizon.first_bound hh) (by positivity)).trans_eq
      (pow_succ _ 127).symm
  refine le_of_pow_le_pow_left₀ (by decide : (128:ℕ) ≠ 0) (by positivity) ?_
  refine (Horizon.high_bound (by decide : 0 < 128)
    ((continuous_field 0 j).sub (continuous_field u j)) hd).trans ?_
  have hx := (le_div_iff₀' (by positivity : (0:ℝ) < (2*A)^127*B)).mp
    ((div_le_iff₀ hr₀).mpr hθ)
  refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans ?_
  rw [mul_pow ε]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ level β r ^ 128))
  change (2*A*level β r)^127 * (B*level β r * ((l:ℝ)/r)) ≤ _
  rw [mul_pow,show level β r ^ 128 = level β r ^ 127 * level β r from pow_succ _ 127]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement
