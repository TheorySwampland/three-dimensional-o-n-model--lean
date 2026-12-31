module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Shade.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two subtractions on the inverted side are readings of the
corresponding deleted densities. Their energies may be taken on
the original side of the inversion. -/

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

def rest (F : Point 2 → ℝ) (z : Point 2) (δ : ℝ) (x : Point 2) := F x * omitBall z δ x

def marked (F : Point 2 → ℝ) (t : ℝ) (x : Point 2) := F x * mask t x

theorem energy_eq (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (h : Upper (3-Δ) A F) (hA : 0 ≤ A)
    (hY : DensityReads hu (future.indicator (Focus.source L (3-Δ) F)) Y) :
    energy Δ (future.indicator (Focus.source L (3-Δ) F)) = energy Δ (future.indicator F) := by
  have hδ : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have k := Focus.upper hL (by linarith only [hΔ.2] : 0 ≤ 3-Δ) h hA
  obtain ⟨X,hX⟩ := h.reads hu hδ
  have he := Disk.transfer hd hc hm hu hδ _ (circle_pos hL) h k
    (Inversion.density_eq _ _ _ _) hX hY
  rw [← hY.norm_sq hδ,← hX.norm_sq hδ,Relocate.related_norm he]

theorem split (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (h : Upper (3-Δ) A F) (hA : 0 ≤ A)
    (hX : DensityReads hu (future.indicator (Focus.source L (3-Δ) F)) X)
    (hY : DensityReads hu (future.indicator (Focus.source L (3-Δ) (rest F z δ))) Y) :
    DensityReads hu (future.indicator (Focus.source L (3-Δ) (small F z δ))) (X-Y) := by
  have k := Focus.upper hL (by linarith only [hΔ.2] : 0 ≤ 3-Δ) h hA
  let φ := fun x => omitBall z δ (invert L x)
  have hs : ContDiffOn ℝ ∞ φ future := (Cylinder.smooth z δ).comp_contDiffOn (smooth L)
  have he : Focus.source L (3-Δ) (rest F z δ) = fun x => Focus.source L (3-Δ) F x * φ x := by
    funext x
    by_cases hx : x ∈ future
    · rw [Focus.source,Focus.source,Inversion.density_eq _ _ _ _ _ hx,
        Inversion.density_eq _ _ _ _ _ hx,rest,mul_assoc]
      rfl
    rw [Focus.source,Focus.source,Inversion.density,Inversion.density,
      indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  have hf : Focus.source L (3-Δ) (small F z δ) =
      fun x => Focus.source L (3-Δ) F x * (1-φ x) := by
    funext x
    by_cases hx : x ∈ future
    · rw [Focus.source,Focus.source,Inversion.density_eq _ _ _ _ _ hx,
        Inversion.density_eq _ _ _ _ _ hx,small,mul_assoc]
      rfl
    rw [Focus.source,Focus.source,Inversion.density,Inversion.density,
      indicator_of_notMem hx,indicator_of_notMem hx,zero_mul]
  rw [he] at hY
  rw [hf]
  exact hX.split ⟨hΔ.1,by linarith only [hΔ.2]⟩ k hs (fun _ => Cylinder.nonneg _ _ _)
    (fun _ => Cylinder.le_one _ _ _) hY

theorem mixed (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hL : 0 < L) (h : Upper (3-Δ) A F) (hA : 0 ≤ A)
    (hX : DensityReads hu (future.indicator (Focus.source L (3-Δ) F)) X)
    (hY : DensityReads hu (future.indicator (Focus.source L (3-Δ) (rest F z δ))) Y)
    (hU : DensityReads hu (future.indicator (marked (Focus.source L (3-Δ) F) t)) U)
    (hV : DensityReads hu (future.indicator (marked (Focus.source L (3-Δ) (rest F z δ)) t)) V) :
    DensityReads hu (future.indicator (Focus.source L (3-Δ) (deleted L t (small F z δ))))
      ((X-Y)-(U-V)) := by
  have k := Focus.upper hL (by linarith only [hΔ.2] : 0 ≤ 3-Δ) h hA
  have k' := Focus.upper hL (by linarith only [hΔ.2] : 0 ≤ 3-Δ) (Cylinder.upper h z δ) hA
  have hδ : Δ ∈ Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  have hu' := hX.split hδ k (mask_smooth t) (mask_nonneg t) (mask_le t) hU
  have hv' := hY.split hδ k' (mask_smooth t) (mask_nonneg t) (mask_le t) hV
  rw [← identity hL] at hu' hv'
  have h₁ : deleted L t (rest F z δ) = rest (deleted L t F) z δ := by
    ext x
    rw [deleted,rest,rest,deleted,mul_right_comm]
  have h₂ : deleted L t (small F z δ) = small (deleted L t F) z δ := by
    ext x
    rw [deleted,small,small,deleted,mul_right_comm]
  change DensityReads hu (future.indicator (Focus.source L (3-Δ) (deleted L t (rest F z δ)))) (Y-V) at hv'
  rw [h₁] at hv'
  rw [h₂,sub_sub_sub_comm]
  exact split hΔ hL (upper hL h t) hA hu' hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Shade
