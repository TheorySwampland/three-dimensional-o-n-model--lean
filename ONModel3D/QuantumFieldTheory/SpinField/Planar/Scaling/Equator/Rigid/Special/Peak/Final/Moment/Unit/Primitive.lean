module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Unit.Flux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! The primitive predictions persist on the inner half of the logarithmic range. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open QFTInfra.Foundation (Point radius)
open Selection.Speed (spacing)
open scoped Topology

namespace Unit

variable {F : Frame} {B : ℝ}


open Rigid.Special.WallFilter (grad m m_smul)

variable {c M q a C u : ℝ}

def distortion (B q : ℝ) := max (B^q) (B^(-q))

theorem positive (h : 0 < B) (q : ℝ) : 0 < distortion B q :=
  lt_max_of_lt_left (rpow_pos_of_pos h _)

theorem unit_le (B q : ℝ) (h : 0 < B) : 1 ≤ distortion B q := by
  unfold distortion
  rw [rpow_neg h.le]
  rcases le_total 1 (B^q) with he|he
  · exact le_max_of_le_left he
  exact le_max_of_le_right ((one_le_inv₀ (rpow_pos_of_pos h _)).mpr he)

theorem distortion_mul (hb : 0 < B) (hu : 0 < u) (q : ℝ) :
    distortion (u*B) q ≤ distortion u q * distortion B q := by
  unfold distortion
  rw [mul_rpow hu.le hb.le,mul_rpow hu.le hb.le]
  exact max_le
    (mul_le_mul (le_max_left ..) (le_max_left ..) (by positivity) (by positivity))
    (mul_le_mul (le_max_right ..) (le_max_right ..) (by positivity) (by positivity))

theorem room (hb : 0 < B) (hd : |log B| ≤ c*M/8)
    (hu : u ∈ Icc (exp (-(c*(M/2)))) (exp (c*(M/2)))) :
    u*B ∈ Icc (exp (-(c*M))) (exp (c*M)) := by
  have hm := abs_le.mp hd
  have hi := abs_nonneg (log B)
  have hv := mul_le_mul_of_nonneg_right hu.1 hb.le
  have hw := mul_le_mul_of_nonneg_right hu.2 hb.le
  constructor
  · refine le_trans ?_ hv
    rw [← exp_log hb,← exp_add,exp_le_exp]
    linarith only [hm.1,hd,hi]
  refine hw.trans ?_
  rw [← exp_log hb,← exp_add,exp_le_exp]
  linarith only [hd,hm.2,hi]

theorem primitive (hb : 0 < B) (hd : |log B| ≤ c*M/8) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (p : Primitive F.ν F.V (exp F.t) M c C q a F.A) :
    Primitive (frame F B).ν (frame F B).V (exp (frame F B).t) (M/2) c C q
      (a * distortion B q) (frame F B).A := by
  rw [time hb]
  refine ⟨p.scalar.smul _,?_,?_,?_⟩
  · intro u hu
    rw [mul_comm (exp F.t) B,← mul_assoc]
    exact (p.reading _ (room hb hd hu)).smul _
  · intro u hu
    have hp := (exp_pos _).trans_le hu.1
    have h₁ := p.price _ (room hb hd hu)
    have h₂ := distortion_mul hb hp q
    change prediction (B^3 • F.A) _ ≤ _
    rw [mul_comm (exp F.t) B,← mul_assoc,prediction_smul,abs_of_pos (pow_pos hb 3)]
    refine (mul_le_mul_of_nonneg_left h₁ (pow_pos hb 3).le).trans ?_
    calc
      _ ≤ B^3*(C*a*((u*B)^3)⁻¹*(distortion u q * distortion B q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)
      _ = _ := by
        change _ = C*(a*distortion B q)*(u^3)⁻¹*distortion u q
        field_simp
  · intro u hu
    have h₁ := p.residual _ (room hb hd hu)
    have hi : (frame F B).V + (1/3:ℝ) • grad (exp F.t*B) (frame F B).A =
        B^4 • (F.V + (1/3:ℝ) • grad (exp F.t) F.A) := by
      rw [← time hb]
      exact funext (defect hb F)
    rw [hi,m_smul,abs_of_pos (pow_pos hb 4),mul_comm (exp F.t) B,← mul_assoc u]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hC
    have he : B^4 = exp (4*log B) := by
      rw [show (4:ℝ) = (4:ℕ) by norm_num,exp_natCast_mul,exp_log hb]
    rw [he,← exp_add,exp_le_exp]
    linarith only [(abs_le.mp hd).2,hd,abs_nonneg (log B)]

end Unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
