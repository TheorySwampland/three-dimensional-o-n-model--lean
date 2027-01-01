module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Transport.Build
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the tiny exponent of the sampled scalar only once across the full wall interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Stress.Fixed NonGaussian Critical
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Insertion.Frame
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Rigid.Special.Source.Distant (Dose trial)
open Rigid.Special.Source.Insertion (mean_sub mass_pos)
open Frame.Shell (δ)

namespace Transport

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ} {P : Pricing F.ν B} {T : Rate F.ν}
    {S : Shell F.ν B g} {p : Hole} {U R L A Q s : ℝ} {X : Observable}


open MeasureTheory Stress.Fixed.Construction.Mesh
variable {W : Source.Lattice.Window} {D p t : ℝ}
variable (h : Packet F S W M a q p D l)

theorem fluctuations (hq : q ∈ Icc 0 s) (hs : s ≤ 1)
    (hR : 1 ≤ R) (hr : 0 < r) (hu : r ≤ R) :
    max ((r/64)^q) ((r/64)^(-q)) ≤ 64*(R/r)^s*R^s := by
  have he := hq.1.trans hq.2
  have hp := zero_lt_one.trans_le hR
  have hm := one_le_rpow ((one_le_div hr).mpr hu) he
  have hh : 1 ≤ 64*(R/r)^s := by linarith only [hm]
  refine max_le ?_ ?_
  · refine (rpow_le_rpow (by positivity) (by linarith only [hr,hu] : r/64 ≤ R) hq.1).trans
      ((rpow_le_rpow_of_exponent_le hR hq.2).trans (le_mul_of_one_le_left (by positivity) hh))
  rw [rpow_neg (by positivity),← inv_rpow (by positivity),inv_div]
  have hk : 64/r ≤ 64*(R/r) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hR]) hr.le
  have hi : 1 ≤ 64*(R/r) := by linarith only [(one_le_div hr).mpr hu]
  refine (rpow_le_rpow (by positivity) hk hq.1).trans
    ((rpow_le_rpow_of_exponent_le hi hq.2).trans ?_)
  rw [mul_rpow (by norm_num) (by positivity)]
  exact (mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le
    (by norm_num : (1:ℝ) ≤ 64) hs).trans_eq (rpow_one _)) (by positivity)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_rpow hR he))

def constant {ν : Construction.Mesh.Grid.Law} (S : Shell ν B g) :=
  (8192:ℝ)^(power S)*(64^4*g.cost)^2

theorem scalar_identity (hr : 0 < r) (hR : 0 < R) :
    r^4*((8192*r/R)^(power S)*
      (g.cost*a*((r/64)^3)⁻¹ * (64*(R/r)^S.η*R^S.η))^2) =
        constant S * a^2 * R^(-2+S.η)*r^S.η := by
  have h₁ : r^(power S) = r^2 * (r^S.η)^3 := by
    rw [power,rpow_add hr,mul_comm (3:ℝ),rpow_mul hr.le]; norm_num
  have h₂ : R^(power S) = R^2 * (R^S.η)^3 := by
    rw [power,rpow_add hR,mul_comm (3:ℝ),rpow_mul hR.le]; norm_num
  have h₃ : R^(-2+S.η) = (R^2)⁻¹ * R^S.η := by
    rw [rpow_add hR,rpow_neg hR.le]; norm_num
  rw [constant,div_rpow (by positivity) hR.le,mul_rpow (by norm_num) hr.le,
    div_rpow hR.le hr.le,h₁,h₂,h₃]
  field_simp

include h

theorem scalar_cost (hr : W.a ≤ r) (hw : S.W*r ≤ R)
    (hd : R ≤ exp (g.c*M)) (hR : 1 ≤ R) :
    r^4 * terminal F S r R ≤ constant S * a^2 * R^(-2+S.η)*r^S.η := by
  have hv := build h hr hw hd
  have hp := hv.positive
  have hx := hv.grow.trans hw
  have hh := zero_lt_one.trans_le hR
  have he := h.primitive.price (r/64)
    ⟨(lower h hr).2.2,by linarith only [hx,hd,hp]⟩
  obtain ⟨_,hL,-⟩ := h.common
  have hq : q ∈ Icc 0 S.η :=
    ⟨h.small.1,by linarith only [hL.slow,S.reserve,S.holder.1]⟩
  have h₀ := g.cost_pos
  have h₁ := h.slice.size
  have ht := he.trans (mul_le_mul_of_nonneg_left
    (fluctuations hq (by linarith only [S.small.2]) hR hp hx) (by positivity))
  unfold terminal
  rw [← scalar_identity (S := S) hp hh]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (prediction_nonneg ..) ht 2) (by positivity)) (by positivity)

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
