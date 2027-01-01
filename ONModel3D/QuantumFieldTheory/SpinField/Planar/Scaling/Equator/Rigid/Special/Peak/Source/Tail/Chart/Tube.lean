module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The special flow avoids its pole on the entire support of a
sufficiently narrow angular probe. Both the image radius and its
reciprocal have one bound on this closed tube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

variable {v K : ℝ}

def activeTube (H : WindowBound n) :=
  tube (H.R+1) ∩ {p | H.δ/2 ≤ ‖p.1.2‖}

def tubeImage (p : Motion.Parameters) := path p.1.1 p.1.2 p.2.1

theorem activeTube_compact (H : WindowBound n) : IsCompact (activeTube H) :=
  (tube_compact _).inter_right (isClosed_le continuous_const (by fun_prop))

theorem activeTube_pos {H : WindowBound n} {p : Motion.Parameters} (hp : p ∈ activeTube H) :
    0 < denominator p.1.1 p.1.2 p.2.1 :=
  near_denominator hp.1.1.2.1 hp.1.2

theorem tubeImage_ne {H : WindowBound n} {p : Motion.Parameters} (hp : p ∈ activeTube H) :
    tubeImage p ≠ 0 := by
  intro he
  have hr := path_reverse (activeTube_pos hp)
  unfold tubeImage at he
  rw [he,path_origin] at hr
  have hx : H.δ/2 ≤ ‖p.1.2‖ := hp.2
  rw [← hr,norm_zero] at hx
  exact (half_pos H.gap).not_ge hx

theorem tubeImage_continuous (H : WindowBound n) :
    ContinuousOn tubeImage (activeTube H) := by
  have hd : Continuous (fun p : Motion.Parameters => denominator p.1.1 p.1.2 p.2.1) := by
    simp only [denominator,quadratic_dot,dotProduct]
    fun_prop
  have hn : Continuous (fun p : Motion.Parameters => p.1.2 +
      (p.2.1*quadratic p.1.2) • p.1.1) := by
    simp only [quadratic_dot,dotProduct]
    fun_prop
  exact (hd.continuousOn.inv₀ (fun _ hp => (activeTube_pos hp).ne')).smul hn.continuousOn

theorem tubeImage_bound (H : WindowBound n) :
    ∃ A > (0:ℝ), ∀ p ∈ activeTube H, ‖tubeImage p‖ ≤ A ∧ ‖tubeImage p‖⁻¹ ≤ A := by
  have hc := (tubeImage_continuous H).norm
  have hd := hc.inv₀ (fun _ hp => (norm_pos_iff.mpr (tubeImage_ne hp)).ne')
  obtain ⟨A,ha⟩ := (activeTube_compact H).exists_bound_of_continuousOn (hc.add hd)
  refine ⟨|A|+1,by positivity,fun p hp => ?_⟩
  have he := ha p hp
  rw [Pi.add_apply,Pi.inv_apply,Real.norm_eq_abs] at he
  have hn := (le_abs_self _).trans he
  have hi := inv_nonneg.mpr (norm_nonneg (tubeImage p))
  constructor <;> linarith only [hn,hi,norm_nonneg (tubeImage p),le_abs_self A]

theorem probe_in_tube (H : WindowBound n) (hh : 0 < h) (hs : h ≤ H.δ/2)
    (hv : v ∈ Icc (0:ℝ) 1) (hx : Cap.window n x ≠ 0) (hy : Diagonal.probe h x y ≠ 0) :
    ((x,y),(v,0)) ∈ activeTube H := by
  have he : ‖y-x‖ < h := lt_of_not_ge fun h' =>
    hy (Equator.Quiet.Profile.Insertion.kernel_zero hh h')
  have he' := norm_le_norm_add_norm_sub x y
  have hf := norm_le_norm_add_norm_sub y x
  rw [norm_sub_rev] at he
  obtain ⟨ha,hb⟩ := active_radius H hx
  refine ⟨⟨⟨⟨?_,?_⟩,hv,⟨le_rfl,zero_le_one⟩⟩,?_⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    exact hb.trans (le_add_of_nonneg_right zero_le_one)
  · rw [Metric.mem_closedBall,dist_zero_right]
    linarith only [hb,he,he',hs,H.small]
  · change dist x y ≤ 1/2
    rw [dist_eq_norm]
    linarith only [he,hs,H.small]
  change H.δ/2 ≤ ‖y‖
  rw [norm_sub_rev] at hf
  linarith only [hf,ha,he,hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
