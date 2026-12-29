module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Pairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The test at one energy is a sequence of continuous
measurements on the original Hilbert space. Its operator cost
on a cylinder is polynomial in that cylinder's half width, with
a depth-independent coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical Stress MeasureTheory Reference Meet.Reading Filter
open Stress.Insertion.Radial (flow Eigen)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

structure Observation (d : ℝ) (w : space Q Δ) extends Exterior v w where
  low : d ≤ 3
  mode : Eigen (magneticExtension (normalizedKernel Q)) Δ d w
  match_field : ∀ (n : ℕ) (f : (↥(box n) → A) → ℝ) (k : ℕ),
    4*((n:ℝ)+1) < (width m:ℝ)^k →
    ⟪toExterior.letter,(Orbit.step v.fixed ^ k) ((Hilbert.tests v.q).expand (box n) f)⟫ =
      ⟪(v.cylinder f).read v.system,
        flow (magneticExtension (normalizedKernel Q)) Δ (toExterior.radius n k)
          toExterior.state⟫

variable {v} {w : space Q Δ}

theorem cylinder_bound {n : ℕ} (f : (↥(box n) → A) → ℝ) :
    ‖(v.cylinder f).read v.system‖ ≤ ‖(Hilbert.tests v.q).expand (box n) f‖ := by
  have ht := mean_norm v.actual.draw (by decide : 0 < 2) n f
  simp only [Nat.cast_ofNat] at ht
  refine (v.cylinder f).read_norm v.system |>.trans (ht.trans_eq ?_)
  rw [← toReal_eLpNorm,Lp.norm_def]

namespace Observation

variable (a : Observation v d w)

def cost := (4* a.R.val)^3 * ‖a.letter‖ + (‖w‖+‖a.state-w‖) * 8

theorem cost_nonneg : 0 ≤ a.cost := by
  have h : 0 < a.R.val := a.R.property
  unfold cost
  positivity

theorem depth (n : ℕ) : Tendsto (a.radius n) atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans v.wide)
  exact (tendsto_const_nhds (x := (Model.ball n).val)).div_atTop
    (hp.const_mul_atTop a.R.property)

theorem bound {n : ℕ} (f : (↥(box n) → A) → ℝ) (k : ℕ) :
    |a.gauge d k ((Hilbert.tests v.q).expand (box n) f)| ≤
      a.cost * ((n+1:ℝ)^3 * ‖(Hilbert.tests v.q).expand (box n) f‖) := by
  let F := (Hilbert.tests v.q).expand (box n) f
  have hR : 0 < a.R.val := a.R.property
  rw [Exterior.gauge_apply]
  rcases le_or_gt ((width m:ℝ)^k) (4*((n:ℝ)+1)) with hk|hk
  · have h₁ : a.scale k ^ d ≤ (4*a.R.val*((n:ℝ)+1))^3 := by
      refine le_trans (b := a.scale k ^ (3:ℝ))
        (Real.rpow_le_rpow_of_exponent_le (a.scale_one k) a.low) ?_
      rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
      refine pow_le_pow_left₀ (a.scale_pos k).le ?_ _
      exact (mul_le_mul_of_nonneg_left hk hR.le).trans_eq (by ring)
    have h₂ := (abs_real_inner_le_norm a.letter ((Orbit.step v.fixed^k) F)).trans
      (mul_le_mul_of_nonneg_left (Orbit.iterate_norm v.fixed k F) (norm_nonneg _))
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos (a.scale_pos k) d)]
    refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (show 0 ≤ (‖w‖+‖a.state-w‖)*8 by positivity)) (by positivity))
    unfold F
    exact le_of_eq (by ring)
  obtain ⟨α,hg⟩ := Annulus.gap v.system
  rw [a.match_field n f k hk]
  have hb : 1 ≤ (Model.ball n).val := by
    change 1 ≤ 2*((n:ℝ)+1)
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  refine (uniform hg a.mode a.low a.state_sub (a.unit hk) (a.scale_pos k)
    (a.mul_radius n k) hb).trans ?_
  have h₁ := cylinder_bound (v := v) f
  refine (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hb) _))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (show 0 ≤ (4*a.R.val)^3*‖a.letter‖ by positivity)) (by positivity))
  change (‖w‖+‖a.state-w‖)*(2*((n:ℝ)+1))^3*‖F‖ ≤ _
  exact le_of_eq (by unfold F; ring)

end Observation
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
