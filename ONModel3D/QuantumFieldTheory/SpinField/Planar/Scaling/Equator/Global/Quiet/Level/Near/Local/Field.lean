module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Local.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Local.Increment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The realized reading at a compact signed perturbation of the
uniform background. The same vacuum displacement enters the local
comparison and the tilted interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Collision (Window)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Polar (doubled doubled_smul)
open Ward (Positive)
open scoped Topology ContDiff

variable {Q : FieldLaw 2} {c Δ A B T s t : ℝ} {x : Point 2} {f : RealTest}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

def uniform (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure) := doubled hz (Sphere.half hu)

def field (Δ T : ℝ) (f : RealTest) (y : Point 2) := T * Sphere.weight (3-Δ) y + f y

theorem field_smooth (Δ T : ℝ) (f : RealTest) : ContDiff ℝ ∞ (field Δ T f) :=
  (contDiff_const.mul (Sphere.smooth_weight _)).add (f.smooth ⊤)

theorem field_upper (hf : ∀ y, |f y| ≤ A * Sphere.weight (3-Δ) y)
    (hfit : A ≤ T) (hb : T+A ≤ B) :
    Upper (3-Δ) B (field Δ T f) := by
  refine ⟨(field_smooth _ _ _).contDiffOn,fun y => ?_,fun y => ?_⟩
  · unfold field
    linarith only [(abs_le.mp (hf y)).1,mul_le_mul_of_nonneg_right hfit (Sphere.weight_pos (3-Δ) y).le]
  unfold field
  linarith only [(abs_le.mp (hf y)).2,mul_le_mul_of_nonneg_right hb (Sphere.weight_pos (3-Δ) y).le]

theorem uniform_bulk (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hT : 0 ≤ T) :
    Density.Bulk hu (fun y => T * Sphere.weight (3-Δ) y) (T • uniform hu hz) := by
  rw [uniform,← doubled_smul]
  exact Density.double hz hΔ (Upper.spherical _ hT)
    (fun x => by rw [Sphere.reflection_weight]) (spherical_reads hu hΔ hT)

theorem positive (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) : Positive hu (uniform hu hz) := by
  simpa only [one_smul] using (uniform_bulk hu hz hΔ zero_le_one).positive

theorem perturb (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hT : 0 ≤ T)
    (hf : HasCompactSupport ⇑f) (h : Upper (3-Δ) B (field Δ T f)) :
    Density.Bulk hu (field Δ T f) (T • uniform hu hz + reading hu f) := by
  have h₁ : ContDiff ℝ ∞ (fun y => T * Sphere.weight (3-Δ) y) := contDiff_const.mul (Sphere.smooth_weight _)
  have ht := (uniform_bulk hu hz hΔ hT).limit hΔ (Screen.series h₁ (Upper.spherical _ hT))
  let h₂ := field_smooth Δ T f
  refine ⟨B,_,Screen.series h₂ h,(ht.add (tendsto_const_nhds (x := reading hu f))).congr' ?_⟩
  obtain ⟨K,hK⟩ := hf.isCompact.exists_bound_of_continuousOn Sphere.smooth_radius.continuous.continuousOn
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with n hn
  have he : Screen.exhaust h₁ n + f = Screen.exhaust h₂ n := by
    apply SchwartzMap.ext
    intro y
    rw [add_apply,Screen.exhaust_apply,Screen.exhaust_apply,field]
    by_cases hy : y ∈ tsupport ⇑f
    · have hh := ((le_abs_self _).trans (hK y hy)).trans hn
      rw [smoothTransition.one_of_one_le (by linarith only [hh]),mul_one,mul_one]
    rw [image_eq_zero_of_notMem_tsupport hy,add_zero,add_zero]
  exact (map_add (Stack.readLinear hu) _ _).symm.trans (congrArg (reading hu) he)

theorem sandwich (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A)
    (hf : Small Δ x s A f) (ht : 0 ≤ t) (T : ℝ) :
    let X := uniform hu hz
    let V := T • X + t • reading hu f
    Positive hu (V - (T-t*A) • X) ∧ Positive hu ((T+t*A) • X - V) := by
  have h₁ := hf.scale t
  rw [abs_of_nonneg ht] at h₁
  have h₂ := hf.scale (-t)
  rw [abs_neg,abs_of_nonneg ht] at h₂
  have hp := mul_nonneg ht hA
  have ha := (perturb hu hz hΔ hp h₁.compact (field_upper (h₁.bound hp) le_rfl le_rfl)).positive
  have hb := (perturb hu hz hΔ hp h₂.compact (field_upper (h₂.bound hp) le_rfl le_rfl)).positive
  rw [show reading hu (t • f) = t • reading hu f from map_smul (Stack.readLinear hu) t f] at ha
  rw [show reading hu ((-t) • f) = (-t) • reading hu f from map_smul (Stack.readLinear hu) _ _,
    neg_smul] at hb
  dsimp only
  rw [sub_smul,add_smul]
  constructor
  · convert ha using 1
    abel
  convert hb using 1
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Local
end
