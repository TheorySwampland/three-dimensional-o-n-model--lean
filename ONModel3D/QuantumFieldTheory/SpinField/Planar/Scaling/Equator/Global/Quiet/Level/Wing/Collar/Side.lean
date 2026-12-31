module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Mark
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local level condition and the enlarged slit coincide
on the endpoint frame. Their common exterior is the true arc on
the other side of the supporting circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Metric Biarc
open Strong.Opening (inset enlarged exterior total)
open Strong.Hinge (arc)
open scoped RealInnerProductSpace

variable {w l b s a : ℝ} {f : Frame} {p : ℝ × ℝ} {i : Bool} {z : ℂ}

theorem shell_inside {t : ℝ} (ht : 0 ≤ t) (he : t < sign i*coord f (stereo z))
    (ho : t < l/6-|offset w l z|) :
    t < shell f p w l z ↔ t < depth w (bend p i) z := by
  rw [shell,lt_min_iff,and_iff_right ho,cap,lt_max_iff,lt_max_iff,lt_min_iff,lt_min_iff,lt_min_iff]
  cases i
  · change t < -1*coord f (stereo z) at he
    have hi : ¬ t < coord f (stereo z) := by linarith only [he,ht]
    have hh : t < -coord f (stereo z) := by linarith only [he]
    simp only [hi,hh,true_and,false_and,or_false,bend,Bool.false_eq_true,ite_false]
    exact ⟨fun hh => hh.elim And.left id,Or.inr⟩
  change t < 1*coord f (stereo z) at he
  have hi : ¬ t < -coord f (stereo z) := by linarith only [he,ht]
  have hh : t < coord f (stereo z) := by linarith only [he]
  simp only [hi,hh,true_and,false_and,false_or,bend,ite_true]
  exact ⟨fun hh => hh.elim And.right id,Or.inr⟩

theorem arc_limit (hg : f.normal = triple 0 1 0)
    (ha : |a| ≤ 11) (hz : ‖z‖ ≤ 1/1000) (hs : 0 ≤ f.score a (stereo z)) :
    z ∈ closure (arc f a) := by
  let p := Pivot.Support.based f a
  have hp : p.Upright :=
    (Pivot.Support.based_form f ha (show (0:ℝ) ≤ 1 from zero_le_one)).upright le_rfl
      (by rw [hg,sub_self,norm_zero]; norm_num)
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let u := min (ε/2) (1/1000)
  have hu : 0 < u := lt_min (half_pos hε) (by norm_num)
  have hu' : u ≤ 1/1000 := min_le_right _ _
  have hi := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hh : |2*z.re + -u| ≤ 3/1000 :=
    abs_le.mpr ⟨by linarith only [hi.1,hu'],by linarith only [hi.2,hu]⟩
  have hm := mul_le_mul hp.bend hh (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  have hk : (p.cut+p.pole 0)*(2*z.re + -u)-4*p.pole 1 < 0 := by
    linarith only [hp.normal,(abs_le.mp hm).2]
  refine ⟨z+(-u) • (1:ℂ),?_,?_⟩
  · change 0 < p.score (stereo (z+(-u) • (1:ℂ)))
    rw [← mul_pos_iff_of_pos_right (by positivity : 0 < 4+‖z+(-u) • (1:ℂ)‖^2),
      Pivot.Support.rise_eq]
    exact add_pos_of_nonneg_of_pos (mul_nonneg hs (by positivity))
      (mul_pos_of_neg_of_neg (neg_neg_of_pos hu) hk)
  rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_pos hu,norm_one,mul_one]
  exact (min_le_left _ _).trans_lt (half_lt_self hε)

namespace Label

variable (h : Label f p w l b s)
include h

theorem inside (hz : z ∈ h.frame i) :
    z ∈ inset (shell f p w l) s ↔ 0 < f.score (active p w s i) (stereo z) := by
  obtain ⟨ho,ht⟩ := h.interval hz
  have hu : s < l/6-|offset w l z| := by
    linarith only [ho,h.level.2,h.room.thin,h.room.length.1]
  have hh := h.room.interval (ho.trans (by linarith only [h.room.length.1]))
  exact (shell_inside h.level.1.le ht hu).trans (depth_iff h.base h.normal h.room.scale.1
    (by linarith only [hh.1,h.room.scale.1]) _ _)

theorem enlarged_iff (hz : z ∈ h.frame i) :
    z ∈ enlarged (shell f p w l) (cut w l b) b s ↔ z ∈ inset (shell f p w l) s := by
  change s < max _ _ ↔ s < shell f p w l z
  rw [lt_max_iff,or_iff_left]
  exact not_lt.mpr (by linarith only [h.room.room (h.interval hz).1,h.level.1])

theorem outside (i : Bool) :
    exterior (enlarged (shell f p w l) (cut w l b) b s) ∩ h.frame i =
      arc (h.reversed i) (-active p w s i) ∩ h.frame i := by
  ext z
  rw [mem_inter_iff,mem_inter_iff]
  refine and_congr_left fun hz => ?_
  change z ∉ closure _ ↔ 0 < (h.reversed i).score _ (stereo z)
  rw [h.price_score,neg_pos]
  have he (u : ℂ) (hu : u ∈ h.frame i) :
      u ∈ enlarged (shell f p w l) (cut w l b) b s ↔ u ∈ arc f (active p w s i) :=
    (h.enlarged_iff hu).trans (h.inside hu)
  have hh := Strong.Taper.closure_local ((h.reversed i).disk_open _) hz he
  rw [hh]
  constructor
  · intro hc
    have hi := h.room.interval ((h.interval hz).1.trans (by linarith only [h.room.length.1]))
    have ht := short_norm (h.room.scale.2.trans (by norm_num)) hi.2
    exact lt_of_not_ge (fun hy => hc (arc_limit h.normal (h.bend_bound i)
      (by linarith only [ht,h.room.scale.2]) hy))
  intro hn hc
  have ha : arc f (active p w s i) ⊆ {u | 0 ≤ f.score (active p w s i) (stereo u)} :=
    fun u hu => (show 0 < f.score (active p w s i) (stereo u) from hu).le
  exact hn.not_ge (closure_minimal ha
    (isClosed_le continuous_const (Strong.Hinge.continuous_score f _)) hc)

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
