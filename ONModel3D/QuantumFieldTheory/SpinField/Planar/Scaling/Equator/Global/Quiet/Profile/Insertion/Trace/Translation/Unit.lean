module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Translation.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Axial.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-point velocity divided by the physical denominator
is exactly the logarithmic central slope. Its inverse report
normalization is uniformly bounded on the reference interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation

open Critical NonGaussian Real MeasureTheory Stress.Fixed
open Selection.Observation.Estimate
open Selection.Speed (spacing)
open Threshold (axial axial_pos axial_antitone)
open Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos leg_sq growth_of_contact)
open Peak.Wall (terminal)
open Construction.Response (mesh)
open Construction.Displacement renaming step → axisStep
open Rigid.Special.Source.Reference (site_norm trace_integral)
open Rigid.Special.Source.Reference renaming site → axialSite

variable {ν : State} {F : Frame} {k : ℕ} {B C α t ε G : ℝ}

theorem velocity_eq_slope (hν : IsFreeBoundaryState betaChi F.ν) (hk : 1 ≤ k) :
    velocity F.ν (fun _ => 0) ![0,axialSite k] / divisor F (axialSite k) =
      Axial.slope F.ν k := by
  have hp : axialSite k + axisStep 0 = axialSite (k+1) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [axialSite,axisStep]
    simp [axialSite,axisStep,Pi.single_eq_of_ne hi]
  have hm : axialSite k - axisStep 0 = axialSite (k-1) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp [axialSite,axisStep,Int.ofNat_sub hk]
    simp [axialSite,axisStep,Pi.single_eq_of_ne hi]
  rw [Contact.velocity_pair hν,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_zero,sub_zero,
    Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [Contact.derivative,hp,hm,divisor,trace_integral hν,Axial.slope]
    have h (j : ℕ) : Contact.pair F.ν (axialSite j) = axial F.ν j/2 := rfl
    rw [h,h,show (axialSite k 0:ℝ) = k by simp [axialSite]]
    ring
  intro i _ hi
  simp only [Contact.derivative,axialSite,Pi.single_eq_of_ne hi,Int.cast_zero,zero_div,zero_mul]

def report (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) :=
  (varianceUnit ν (Threshold.twoPoint_nonneg hν) (mesh (terminal t))).val

theorem report_price (g : Growth ν α C) (ht : 0 ≤ t)
    (hb : 1 ≤ B) (hk : (k:ℝ) ≤ B*exp t) :
    1 ≤ 2*C*(C*(2*B))^2 * report g.free t^2 * (axial ν k/2) := by
  let n := terminal t
  have hn : 1 ≤ n := Ward.Stream.terminal_pos ht
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hr : exp t/2 < n := Nat.div_two_lt_floor (one_le_exp ht)
  have hc := g.constant_pos
  have hB := zero_lt_one.trans_le hb
  have he : leg ν n ≤ C*(2*B) * leg ν k := by
    rcases le_total n k with h|h
    · refine (Single.leg_le g hn h).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ hc.le) (leg_pos g.free _).le)
      rw [div_le_iff₀ hn']
      linarith only [hk,mul_le_mul_of_nonneg_left hr.le hB.le]
    refine (sqrt_le_sqrt (axial_antitone g.free h)).trans
      (le_mul_of_one_le_left (leg_pos g.free k).le ?_)
    exact one_le_mul_of_one_le_of_one_le g.constant (by linarith only [hb])
  have h₁ := pow_le_pow_left₀ (leg_pos g.free n).le he 2
  rw [leg_sq g.free,mul_pow,leg_sq g.free] at h₁
  have h₂ := (g.density n hn).2.trans (mul_le_mul_of_nonneg_left h₁ hc.le)
  have h₃ : report g.free t * Singular.unit ν (spacing t) = 1 := Ward.Stream.unit_eq g.free ht
  have h₄ := congrArg (fun x : ℝ => x^2) h₃
  rw [mul_pow,Singular.unit_sq g.free,Ward.Stream.radius_eq ht,one_pow] at h₄
  exact (h₄.symm.le.trans (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))).trans_eq (by ring)

theorem normalized_error (g : Growth F.ν α C) (ht : 0 ≤ F.t) (hb : 1 ≤ B)
    (hk : (k:ℝ) ≤ B*exp F.t) (hp : 1 ≤ k)
    (he : |report g.free F.t^2 * (G - velocity F.ν (fun _ => 0) ![0,axialSite k])| ≤ ε) :
    |G / divisor F (axialSite k) - Axial.slope F.ν k| ≤ 2*C*(C*(2*B))^2 * ε := by
  have hc := g.constant_pos
  have h₁ := report_price g ht hb hk
  have hd : 0 < divisor F (axialSite k) := by
    rw [divisor,trace_integral g.free]
    exact half_pos (axial_pos g.free k)
  rw [← velocity_eq_slope g.free hp,← sub_div,abs_div,abs_of_pos hd,div_le_iff₀ hd]
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at he
  rw [divisor,trace_integral g.free]
  refine (le_mul_of_one_le_left (abs_nonneg _) h₁).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*C*(C*(2*B))^2))
      (half_pos (axial_pos g.free k)).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Translation
end
