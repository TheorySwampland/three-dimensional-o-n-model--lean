module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The small shift loss controls the entire calibration profile, including both insertion lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Expansion (affine)

namespace Chart

variable {F : Frame} {G : Primitive.Control} {B D M C a q p l σ K H L t u v ρ m e β : ℝ}
    {j : Site} {f g ω : Point 2 → ℝ} {x c y z : Point 2}
    {S : Shell F.ν B G} {w : Window}

def ceiling (D ρ p : ℝ) := D*exp 2*ρ^(-2*p)

theorem ceiling_one (hD : 1 ≤ D) (hr : ρ ∈ Ioc (0:ℝ) 1) (hp : 0 < p) :
    1 ≤ ceiling D ρ p := by
  have hρ := hr.1
  have hu := rpow_le_rpow_of_exponent_ge hρ hr.2 (show -2*p ≤ 0 by linarith only [hp])
  rw [rpow_zero] at hu
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hD (one_le_exp (by norm_num))) hu

theorem calibrated (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hp : p ∈ Ioc (0:ℝ) 1) (hβ : 4*p ≤ β/2) (y : Point 2) :
    exp (2*p*|ω y|) ≤ exp 2*ρ^(-2*p)*depth (y-c)^(β/2) := by
  have he := (s.length_bound d y).2
  rw [lengths] at he
  rw [rpow_def_of_pos d.unit.1,rpow_def_of_pos (depth_pos _),← exp_add,← exp_add,exp_le_exp]
  have hi := mul_le_mul_of_nonneg_left he hp.1.le
  have hv := mul_le_mul_of_nonneg_left hβ (log_nonneg (depth_one (y-c)))
  linarith only [hi,hv,hp.2]

variable (h : Packet F S w M a q p D l)
    (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hs : Widths w G S.μ e m M)
    (hm : 5 ≤ m) (he : 12*e ≤ 1)

include h s d hs hm he

theorem plate (hy : ‖y‖ ≤ 4*w.L) : |ω y| ≤ M/2 := by
  have hv := length_range s d (show ∀ y, |ω y-ω y| ≤ 1 from fun y => by rw [sub_self,abs_zero]; norm_num)
    (hy.trans (mul_le_mul_of_nonneg_left hs.outer (by norm_num))) hs.domain.2 (hm.trans hs.domain.2)
  linarith only [hv,mul_le_mul_of_nonneg_right he h.depth]

theorem field (hb : β ∈ Ioc (0:ℝ) (1/2)) (hi : 4*p ≤ β/2) :
    Distance.Field F w ω c a (ceiling D ρ p) β := by
  have ha := h.slice.size
  have hv := zero_lt_one.trans_le h.budget
  obtain ⟨_,hL,-⟩ := h.common
  refine ⟨ceiling_one h.budget d.unit h.exponent,ha,hb,fun j hj => ?_⟩
  have hx := hL.count (ω (F.position j)) (plate h s d hs hm he hj)
  have ht := calibrated s d ⟨h.exponent,by linarith only [hi,hb.2]⟩ hi (F.position j)
  exact hx.trans ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ D*a)).trans_eq
    (by unfold ceiling; ring))

theorem drift_bound (hd : Drift F M a p D) (hb : β ≤ 1/2) (hi : 4*p ≤ β/2)
    (hy : ‖y‖ ≤ 4*w.L) :
    |Source.Insertion.drift F.ν (F.t+ω y)/a| ≤ ceiling D ρ p * depth (y-c)^(β/2) := by
  have ha := h.slice.size
  have hv := zero_lt_one.trans_le h.budget
  rw [abs_div,abs_of_pos ha,div_le_iff₀ ha]
  have ht := calibrated s d ⟨h.exponent,by linarith only [hi,hb]⟩ hi y
  exact (hd _ (plate h s d hs hm he hy)).trans
    ((mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ D*a)).trans_eq
      (by unfold ceiling; ring))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
