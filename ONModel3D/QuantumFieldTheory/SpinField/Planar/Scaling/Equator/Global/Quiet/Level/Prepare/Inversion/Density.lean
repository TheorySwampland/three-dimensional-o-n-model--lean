module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Inversion.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith

/-! Transport of an upper density and the corresponding normalized
time-zero vector. The weight bound after inversion is uniform over the
whole class of sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Inversion

open Critical.Interaction (Scales)
open Critical MeasureTheory Set Real Disk
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)

variable {A d s : ℝ} {F : Point 2 → ℝ}

/-- The extra factor in the upper bound for the density. -/
def increase (w : ℂ) (s d : ℝ) : ℝ := max 1 (distortion w s ^ d)

theorem one_le_increase (w : ℂ) (s d : ℝ) : 1 ≤ increase w s d := le_max_left _ _

def density (w : ℂ) (s d : ℝ) (F : Point 2 → ℝ) : Point 2 → ℝ :=
  future.indicator fun x => factor w s x ^ d * F (turn w s x)

theorem density_eq (w : ℂ) (s d : ℝ) (F : Point 2 → ℝ) (x : Point 2) (hx : x ∈ future) :
    density w s d F x = factor w s x ^ d * F (turn w s x) := indicator_of_mem hx _

theorem upper (w : ℂ) (hs : 0 < s) (hd : 0 ≤ d) (h : Upper d A F) (hA : 0 ≤ A) :
    Upper d (A * increase w s d) (density w s d F) where
  smooth := (((factor_smooth w s).rpow_const_of_ne (p := d)
    fun _ hx => (factor_pos w hs hx).ne').mul
      (h.smooth.comp (turn_smooth w s) (fun _ hx => turn_future w hs hx))).congr
        (fun x hx => density_eq w s d F x hx)
  nonneg x := by
    by_cases hx : x ∈ future
    · rw [density_eq _ _ _ _ _ hx]
      exact mul_nonneg (rpow_nonneg (factor_pos w hs hx).le _) (h.nonneg _)
    rw [density,indicator_of_notMem hx]
  le x := by
    by_cases hx : x ∈ future
    · rw [density_eq _ _ _ _ _ hx]
      refine (mul_le_mul_of_nonneg_left (h.le _) (rpow_nonneg (factor_pos w hs hx).le d)).trans ?_
      rw [mul_left_comm,mul_assoc]
      exact mul_le_mul_of_nonneg_left ((turn_weight w hs hd hx).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Sphere.weight_pos _ _).le)) hA
    rw [density,indicator_of_notMem hx]
    exact mul_nonneg (mul_nonneg hA (zero_le_one.trans (one_le_increase _ _ _))) (Sphere.weight_pos _ _).le

variable {Q : FieldLaw 2} {Δ c : ℝ}
    (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {X Y : Lp ℝ 2 Q.toMeasure}

theorem source (w : ℂ) (hs : 0 < s) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (h : Upper (3-Δ) A F) (hA : 0 ≤ A)
    (hX : DensityReads hu (future.indicator F) X)
    (hY : DensityReads hu (future.indicator (density w s (3-Δ) F)) Y)
    (hx : MemLp (fun v => exp (X v)) 2 Q.toMeasure)
    (hy : MemLp (fun v => exp (Y v)) 2 Q.toMeasure) :
    lawCircle hd hc hm w hs (fieldSource hx) = fieldSource hy := by
  have hg := upper w hs (by linarith only [hΔ.2] : 0 ≤ 3-Δ) h hA
  have hr := Disk.transfer hd hc hm hu ⟨hΔ.1,by linarith only [hΔ.2]⟩ w hs h hg
    (density_eq _ _ _ _) hX hY
  have he : lawCircle hd hc hm w hs (expVector hx) = expVector hy :=
    hr.project (f := fun t => (exp t : ℂ))
      (Complex.continuous_ofReal.measurable.comp measurable_exp) (lift_ae hx) (lift_ae hy)
  rw [fieldSource,fieldSource,map_smul,he,← he,LinearIsometryEquiv.norm_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Inversion
end
