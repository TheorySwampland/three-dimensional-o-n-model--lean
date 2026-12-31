module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Background
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Plane
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Jointly smooth bounded directions and a moving observation
site give continuous profiles off the diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Optics (intensity window Whole)
open Critical
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C d R : ℝ}
    {u : Ultrafilter ℕ} {F : ℕ → Frame} {y : Point 2}
    {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {L D : Point 2 → ℝ}
variable (h : Cloud.Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (Cloud.time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i^2)

include h hρ

theorem profile_continuous {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {V : X → Point 2 → ℝ} {y : X → Point 2} {d T B : ℝ}
    (hd : 2 ≤ d) (hT : 0 < T) (hy : Continuous y)
    (hv : ContDiff ℝ 1 (Function.uncurry V)) (hb : ∀ z q, |V z q| ≤ B) (s : ℝ) :
    ContinuousOn (fun z => Cap.profile (Motion.unitField (Optics.result A φ d) d) d T
      (y z) (V z) s) {z | y z ≠ 0} := by
  let L := fun q => Motion.base q - log T/d
  let P (z : X) := L + s • V z
  have hd' : d ≠ 0 := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hd).ne'
  have hl : Motion.Round L := by
    rw [Motion.Round,show L - Motion.base = (fun _ => -(log T/d)) by
      funext x; simp [L]]
    exact Motion.SmoothTest.const _
  have he : (fun z => Cap.profile (Motion.unitField (Optics.result A φ d) d) d T
      (y z) (V z) s) =
      fun z => Cloud.compactPair A φ (intensity d (P z)) (P z) 0 (y z) := by
    funext z
    rw [Motion.profile_eq _ hd' hT]
    rfl
  rw [he]
  have hc : ContDiff ℝ 1 (Function.uncurry P) :=
    ((Optics.smooth hl).comp contDiff_snd).add (hv.const_smul s)
  have hi : ContDiff ℝ 1 (Function.uncurry (fun z => intensity d (P z))) :=
    (contDiff_const.mul hc).exp
  refine continuous_chart h A hρ hi hc.continuous hy.continuousOn (fun _ hz => hz) ?_
  intro z _
  obtain ⟨M,hM,hm⟩ := Optics.whole hd hl
  refine ⟨M * exp (|-d*s| * B),by positivity,Eventually.of_forall fun w q => ?_⟩
  have hh : intensity d (P w) q = intensity d L q * exp ((-d*s)*V w q) := by
    simp only [intensity,P,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← exp_add]
    congr 1
    ring
  refine ⟨(exp_pos _).le,?_⟩
  rw [hh,mul_right_comm M]
  refine mul_le_mul ((le_abs_self _).trans (hm.bound q)) (exp_le_exp.mpr ?_)
    (exp_pos _).le ((abs_nonneg _).trans (hm.bound _))
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hb _ _) (abs_nonneg _))

theorem measurable (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T) :
    Measurable (constantKernel (Motion.unitField (Optics.result A φ d) d) T) := by
  refine measurable_of_continuousOn_compl_singleton 0 ?_
  have he := profile_continuous h A hρ (V := fun _ : Point 2 => (0 : Point 2 → ℝ))
    hd hT continuous_id contDiff_const (B := 0) (by simp) 0
  simp only [Cap.profile,zero_mul,mul_zero,exp_zero,mul_one,id_eq] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Surface
end
