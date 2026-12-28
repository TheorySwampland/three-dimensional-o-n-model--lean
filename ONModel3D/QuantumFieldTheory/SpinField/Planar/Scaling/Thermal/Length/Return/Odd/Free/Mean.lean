module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mean
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Pass to two independent finite samples at one temperature.
The exhaustion of their common box is independent of the later
mesh filter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : State}

theorem tendsto_mean (hν : Active ν) {F : Sample Site → ℝ} (hF : Continuous F) :
    Tendsto (fun Λ => mean (XY.freeLaw (temperature hν) Λ) F) atTop (𝓝 (mean ν F)) := by
  have he := XY.tendsto_freeLaw (positive hν).le (Ω := id) fun T => eventually_ge_atTop T
  have ht : Tendsto (fun Λ => XY.freeLaw (temperature hν) Λ) atTop (𝓝 ν) := by
    exact he.mono_right (congrArg nhds (state_eq hν)).ge
  exact ((continuous_mean hF).tendsto _).comp ht

theorem finite_mean (hν : Active ν) (Λ : Finset Site) {F : Sample ↥Λ → ℝ} (hF : Continuous F) :
    mean (XY.freeLaw (temperature hν) Λ) (fun s => F (restrict Λ s)) = Replica.mean (graphOf hν Λ) F := by
  let W := XY.angleWeight (graphOf hν Λ).charge (graphOf hν Λ).coupling 1
  let H (x : ↥Λ → Circle) := ∫ y, F (x,y) * W y ∂XY.product ↥Λ
  let Z := Bridge.vacuum (graphOf hν Λ) 1
  let μ := (XY.freeLaw (temperature hν) Λ).toMeasure
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hc : Continuous H := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := XY.product ↥Λ)
        (f := fun x y => F (x,y) * W y) (hF.mul (hw.comp continuous_snd)) isCompact_univ
  have hi : Integrable (fun s => F (restrict Λ (angles s))) (μ.prod μ) :=
    ((hF.comp (continuous_restrict Λ)).comp continuous_angles).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) :
      (∫ τ, F (restrict Λ (angles (σ,τ))) ∂μ) = H (localAngles Λ σ) / Z :=
    finite_single hν Λ (F := fun y => F (localAngles Λ σ,y))
      (hF.comp (continuous_const.prodMk continuous_id))
  rw [Collision.Replica.Free.mean,integral_prod _ hi,Replica.mean_eq,integral_prod _ (integrable_weighted (graphOf hν Λ) hF)]
  simp_rw [he]
  rw [integral_div,finite_single hν Λ hc,← div_mul_eq_div_div,sq]
  refine congrArg (· / _) (integral_congr_ae (.of_forall fun x => ?_))
  change H x * W x = ∫ y, F (x,y) * (W x * W y) ∂XY.product ↥Λ
  unfold H
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun y => by dsimp only; rw [mul_assoc,mul_comm (W y)])

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
