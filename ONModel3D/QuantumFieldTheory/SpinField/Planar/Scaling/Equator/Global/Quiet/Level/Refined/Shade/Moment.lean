module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Shade.Read
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control of all increments on the same subgaussian scale as
the fan approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Shade

open Critical MeasureTheory Real Set Metric
open Critical.Interaction (radius)
open Critical.Rotation (Plane)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Reading (event)
open Planar.Recovery.Plane (future)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped ENNReal

variable {Δ A δ t : ℝ} {F : Point 2 → ℝ} {z : Point 2}

open Disk (turn factor pole circle_pos)
open Cylinder (omitBall)
open Planar.Recovery.Plane (past halfSpace recordSpace)
open Critical.Interaction (Scales)
open scoped ContDiff

variable {Q : FieldLaw 2} {c σ L e : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun v => c • v) Δ}
    {X Y U V : Lp ℝ 2 Q.toMeasure}

def amount (L Δ A : ℝ) := A * Inversion.increase (pole L) (sqrt 2*L) (3-Δ)
def limit (L Δ A : ℝ) := amount L Δ A * prepareScale Δ

theorem amount_pos (hA : 0 < A) (L Δ : ℝ) : 0 < amount L Δ A :=
  mul_pos hA (zero_lt_one.trans_le (Inversion.one_le_increase _ _ _))

theorem limit_pos (hA : 0 < A) (L Δ : ℝ) : 0 < limit L Δ A :=
  mul_pos (amount_pos hA _ _) (prepareScale_pos _)

variable (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hL : 0 < L) (h : Upper (3-Δ) A F) (hA : 0 < A)
    (hX : DensityReads hu (future.indicator (Focus.source L (3-Δ) F)) X)
    (hY : DensityReads hu (future.indicator (Focus.source L (3-Δ) (rest F z δ))) Y)
    (a : Bounds Δ A L (limit L Δ A) δ e z) (he : 0 < e)

include hd hc hm hΔ hg hL h hA hX hY a he

theorem close : Tame Q.toMeasure rate (e^2*limit L Δ A) (⇑X-⇑Y) := by
  have h₁ := split hΔ hL h hA.le hX hY
  have hs := limit_pos hA L Δ
  refine Tame.congr (h₁.tame ⟨hΔ.1,by linarith only [hΔ.2]⟩ hg (by positivity) ?_)
    (Lp.coeFn_sub X Y)
  unfold small
  rw [energy_eq hd hc hm hΔ hL (Cylinder.removed h z δ) hA.le h₁]
  exact a.full_lt hΔ h hA.le

theorem fits (he' : e ≤ 1) (ht : 0 < t)
    (hU : DensityReads hu (future.indicator (marked (Focus.source L (3-Δ) F) t)) U)
    (hV : DensityReads hu (future.indicator (marked (Focus.source L (3-Δ) (rest F z δ)) t)) V) :
    Noise.Fits Q.toMeasure (limit L Δ A) e t X Y U V := by
  have hδ : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hs := limit_pos hA L Δ
  have hp := amount_pos hA L Δ
  have k : Upper (3-Δ) (amount L Δ A) (Focus.source L (3-Δ) (rest F z δ)) :=
    Focus.upper hL (by linarith only [hΔ.2]) (Cylinder.upper h z δ) hA.le
  refine ⟨hV.control hΔ hg (k.masked t) hp,?_,?_,?_⟩
  · refine (close hd hc hm hΔ hg hL h hA hX hY a he).mono rate_pos (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (by rw [sq]; exact mul_le_of_le_one_right he.le he') hs.le
  · have h₁ := hY.split hδ k (mask_smooth t) (mask_nonneg t) (mask_le t) hV
    refine Tame.congr (h₁.tame hδ hg (by positivity) ?_) (Lp.coeFn_sub Y V)
    rw [limit,← mul_assoc,mul_comm t]
    exact k.sector_lt hΔ hp ht
  have h₂ := mixed hΔ hL h hA.le hX hY hU hV
  refine Tame.congr (h₂.tame hδ hg (by positivity) ?_)
    ((Lp.coeFn_sub (X-Y) (U-V)).trans ((Lp.coeFn_sub X Y).sub (Lp.coeFn_sub U V)))
  unfold small
  rw [energy_eq hd hc hm hΔ hL (upper hL (Cylinder.removed h z δ) t) hA.le h₂]
  exact a.strip_lt hΔ h hA.le hL ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Shade
