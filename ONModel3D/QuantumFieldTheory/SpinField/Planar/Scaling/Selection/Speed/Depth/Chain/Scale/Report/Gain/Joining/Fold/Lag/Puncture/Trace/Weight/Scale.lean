module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Factor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Put the extra inverse volume of the inserted arm into its input once. At the terminal circle recover exactly the same reading and volume factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Finset WordJet TreeJet
open scoped Classical
attribute [local instance] Ring.finite

variable {A : Type} [Fintype A] {S : Finset Site}
    {Q : Model (↥S → A)} {Y T : Ring A S}
    {k n : ℕ} {r δ η χ ω M K H B : ℝ}
    {X Z : Fin 2 → (↥S → A) → Direction}
    {f g : Fin 2 → Y.Out → Direction} {f' g' : Fin 2 → T.Out → Direction}

open PowerSeries
open Exchange.Axis (scale_colors)

def scale {I : Type} (c : ℝ) (F : Fin 2 → I → Direction) :=
  fun i => Exchange.Axis.scaled (F i) (C c)

theorem undo {I : Type} {c : ℝ} (hc : 0 < c) (F : Fin 2 → I → Direction) :
    scale c⁻¹ (scale c F) = F := by
  funext i z
  rw [scale,scale,Exchange.Axis.scaled,Exchange.Axis.scaled,mul_assoc,← map_mul,mul_inv_cancel₀ hc.ne',map_one,mul_one]

theorem Trial.scale_by (h : Trial Q k r η Y X f K) {c : ℝ} (hc : 0 ≤ c) :
    Trial Q k r η Y (scale c X) (scale c f) (c*K) := by
  refine ⟨scale_colors h.colors (C c),fun i => ?_⟩
  have ht := (h.tested i).scale (C c)
  have hx : (fun _ => C c)*X i = scale c X i := by
    funext a
    exact mul_comm _ _
  have hp : (fun y => C c*f i y) = scale c f i := by
    funext a
    exact mul_comm _ _
  rw [hx,hp,testNorm,radius_C,realNorm_eq,abs_of_nonneg hc,mul_left_comm c η K] at ht
  exact ht

omit [Fintype A] in
theorem mass_scale (Y : Ring A S) (k : ℕ) (r : ℝ) (f : Fin 2 → Y.Out → Direction)
    {c : ℝ} (hc : 0 ≤ c) (i : Fin 2) :
    Y.charge.mass k r (scale c f i) = c*Y.charge.mass k r (f i) := by
  rw [Scalar.Charge.mass,Scalar.Charge.mass,Scalar.Charge.mean,Scalar.Charge.mean,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [scale,Exchange.Axis.scaled,mul_comm (f i y),test_scale,abs_of_nonneg hc,mul_left_comm]

theorem area_scale (Q : Model (↥S → A)) (Y : Ring A S) (k : ℕ) (r : ℝ)
    (f g : Fin 2 → Y.Out → Direction) {c : ℝ} (hc : 0 ≤ c) (i : Fin 2) :
    Wedge.area Q Y.kernel k r (scale c f i) (g i) ≤
      c*Wedge.area Q Y.kernel k r (f i) (g i) := by
  have h := Exchange.Axis.area Q Y.kernel k r (f i) (g i) (C c) 1
  have hu : Exchange.Axis.scaled (g i) 1 = g i := funext fun _ => mul_one _
  rw [hu,test_one,mul_one,testNorm,radius_C,realNorm_eq,abs_of_nonneg hc] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
