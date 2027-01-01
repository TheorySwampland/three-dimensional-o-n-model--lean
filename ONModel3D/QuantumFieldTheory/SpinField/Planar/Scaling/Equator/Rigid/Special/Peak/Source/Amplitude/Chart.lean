module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Regular.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The amplitude chart is centered in a bounded disk.
All optical translates on that disk obey the same spherical
density bound, with constants allowed to depend on intensity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude

open Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point radius)
open Strong (density logSize)
open Critical
open scoped Topology

variable {d T t : ℝ} {p y : Point 2}

theorem uniform_log (hp : radius p ≤ 2) (q : Point 2) :
    Motion.base q ≤ logSize 1 p q + (log 3+1) := by
  have h₁ : quadratic p ≤ 1 := by
    rw [quadratic]
    linarith only [pow_le_pow_left₀ (show 0 ≤ radius p from sqrt_nonneg _) hp 2]
  let w := Strong.window 1 p q
  have hq : quadratic q ≤ quadratic (w+p) := by
    rw [show w+p = (1+quadratic p) • q by simp [w,Strong.window],Motion.quadratic_smul]
    exact le_mul_of_one_le_left (quadratic_nonneg _)
      (one_le_pow₀ (le_add_of_nonneg_right (quadratic_nonneg _)))
  have hs := quadratic_nonneg (w-p)
  rw [Motion.quadratic_sub] at hs
  rw [Motion.quadratic_add] at hq
  have h₂ : 1+quadratic q ≤ 3*(1+quadratic w) := by
    linarith only [hq,hs,h₁,quadratic_nonneg w]
  have hv := log_le_log (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg _)) h₂
  rw [log_mul (by norm_num) (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg w)).ne'] at hv
  change Motion.base q ≤ log 3 + Motion.base (Strong.window 1 p q) at hv
  rw [Strong.log_eq]
  linarith only [hv,(Strong.log_bounds p).2,h₁]

theorem envelope (hd : 2 ≤ d) (hp : radius p ≤ 2) (q : Point 2) :
    density d 1 p q ≤ exp (d*(log 3+1)) * Decay.density q := by
  have he : Decay.density q = exp (-2 * Motion.base q) := by
    change (1+quadratic q)^(-(2:ℝ)) = _
    rw [Real.rpow_def_of_pos (add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg q)),
      Motion.base,mul_comm]
  rw [density,Optics.intensity,he,← exp_add]
  have h := mul_le_mul_of_nonneg_left (uniform_log hp q) (by linarith only [hd] : 0 ≤ d)
  exact exp_le_exp.mpr (by linarith only [h,mul_le_mul_of_nonneg_right hd (Strong.log_bounds q).1])

def logarithm (d t : ℝ) (p q : Point 2) := logSize 1 p q - log t/d

theorem chart (hT : 0 < T) (hd : d ∈ Icc 2 3) :
    ∃ B > (0:ℝ), ∃ H ≥ (1:ℝ), ∀ t ∈ Icc (T/2) (2*T), ∀ c : ℝ, |c| ≤ 1 →
      ∀ p y : Point 2, radius p ≤ 2 → radius y ≤ 2 →
        Input B H (t • density d 1 p) (fun q => logarithm d t p q + c) y := by
  obtain ⟨K,_,hk⟩ := Strong.tests hd
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (show ContinuousOn (fun s => log s/d) (Icc (T/2) (2*T)) from
      ((continuousOn_id (s := Icc (T/2) (2*T))).log (fun s hs => (lt_of_lt_of_le (half_pos hT) hs.1).ne')).div_const d)
  let H := max 1 (max (200+M+1) (2*T*K))
  have hh : 200+M+1 ≤ H := (le_max_left ..).trans (le_max_right ..)
  have hh' : 2*T*K ≤ H := (le_max_right ..).trans (le_max_right ..)
  refine ⟨2*T * exp (d*(log 3+1)),by positivity,H,le_max_left ..,?_⟩
  intro t ht c hc p y hp hy
  have ht' := (half_pos hT).trans_le ht.1
  refine ⟨(Strong.smooth d 1 p).const_smul t,
    ((Strong.log_smooth 1 p).continuous.sub continuous_const).add continuous_const,
    le_max_left ..,fun z => ?_,fun z hz => ?_,?_⟩
  · rw [Pi.smul_apply,smul_eq_mul,mul_assoc]
    exact ⟨mul_nonneg ht'.le (Strong.range hd 1 hp z).1,
      mul_le_mul ht.2 (envelope hd.1 hp z) (Strong.range hd 1 hp z).1 (by positivity)⟩
  · have hm := hM t ht
    rw [Real.norm_eq_abs] at hm
    refine (abs_add_le ..).trans ((add_le_add ?_ hc).trans hh)
    exact (abs_sub ..).trans (add_le_add (Strong.log_local le_rfl hp
      (by linarith only [hz])) hm)
  intro z hz p' hp' q hq
  have h₁ : radius z ≤ 2*1 := by
    rcases hz with rfl|hz
    · simp [radius]
    rw [Set.mem_singleton_iff.mp hz, mul_one]
    exact hy
  have he := (hk _ le_rfl _ hp z h₁).varies p' hp' q hq
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,abs_of_pos ht']
  exact (mul_le_mul ht.2 he (abs_nonneg _) (by positivity)).trans
    ((mul_assoc ..).symm.le.trans (mul_le_mul_of_nonneg_right hh' dist_nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Amplitude
end
