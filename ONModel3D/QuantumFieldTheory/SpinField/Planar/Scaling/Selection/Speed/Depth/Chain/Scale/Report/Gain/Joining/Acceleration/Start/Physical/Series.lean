module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Series

/-! Recover the length series at every point of the analytic arc. The neighborhood is independent of the place and of the direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Physical

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {q q' : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Filter MeasureTheory
open Network.Flow.Joint.Density (integrand integrand_form)
open Transfer (Values Pair Vector Dual)
open scoped Topology

variable {o : F.Tables} {d : ℕ} (S : F.Quantity o (Fin F.ends.count × Fin d))
    (hS : S.weight = Weight.one) {W : Values} (z : Fin d → ℝ)
    {P : Flow.Family × Flow.Sphere}

def Sums (S : F.Quantity o (Fin F.ends.count × Fin d)) (hS : S.weight = Weight.one)
    (W : Values) : Prop :=
  ∀ p : Frame.Place d, HasSum (fun n : ℕ => (1/2)^n * (integrand S hS).form W (p,n))
    ((F.insert S hS).form W p)

theorem series {x : ℝ → Table.Map F.Tone} (hx : AnalyticAt ℝ x 0)
    (h₀ : x 0 = F.slice o a.width) :
    ∀ᶠ t in 𝓝 (0:ℝ), Sums S hS (Start.Contact.raw F o a x t) := by
  let E := integrand S hS
  let c := F.placed d
  have ht := hx.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [((Slot.put_limit o a).comp ht).eventually E.eval] with t h p
  let V := Start.Contact.raw F o a x t
  let Y := F.put o a.width (x t)
  have he (n : ℕ) : E.form V (p,n) = E.map Y (a,(p,n)) * c.level a p := (h a (p,n)).symm
  have hs : Summable fun n : ℕ => (1/2)^n * E.form V (p,n) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).mul_right (‖E.map Y‖ * ‖c.level a p‖)) fun n => ?_
    rw [he,norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ (1/2)^n)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Table.norm_eval_le _ _) (norm_nonneg _)) (by positivity)
  change HasSum (fun n : ℕ => (1/2)^n * E.form V (p,n))
    (∫ n : ℕ, (1/2)^n * E.form V (p,n) ∂Measure.count)
  rw [count_series hs.hasSum]
  exact hs.hasSum

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
