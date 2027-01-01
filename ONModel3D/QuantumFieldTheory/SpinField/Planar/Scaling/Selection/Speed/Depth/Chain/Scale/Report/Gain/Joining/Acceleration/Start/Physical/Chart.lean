module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Physical.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Symbol

/-! Sample all input coordinates before taking the directional derivative. The same expansion applies to each basis vector without representing the jet direction by a real path. -/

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
open Transfer (Values)
open Network.Flow.Joint.Density (chart integrand)
open scoped Topology
variable {o : F.Tables} {d : ℕ} {x : (Fin d → ℝ) → Table.Map F.Tone}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {W : Values}
    (Z : F.Solvable ι T d o W)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem chart_series (S : F.Quantity o (Fin F.ends.count × Fin d)) (hS : S.weight = Weight.one)
    (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o a.width) :
    ∀ᶠ t in 𝓝 (0:Fin d → ℝ), Sums S hS (Joint.Density.chart o a x t) := by
  let E := integrand S hS
  let c := F.placed d
  have ht := hx.continuousAt.tendsto
  rw [h₀] at ht
  filter_upwards [((Slot.put_limit o a).comp ht).eventually E.eval] with t h p
  let V := Joint.Density.chart o a x t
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

def joint (a : Wide) (x : (Fin d → ℝ) → Table.Map F.Tone) (z : Fin d → ℝ)
    (P : Flow.Family × Flow.Sphere) (t : Fin d → ℝ) :=
  let R := Joint.Density.chart o a x t
  let L := (Transfer.RealArc.shrink Z).sampled a (F.put o a.width (x t))
  Transfer.localValue F T R R (column (Transfer.RealArc.atoms Z) R z)
    ((Transfer.RealArc.dual Z).form R) L P.1 P.2

theorem joint_form (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o a.width) :
    ∀ᶠ t in 𝓝 (0:Fin d → ℝ), ∀ P, SoundAt F T F.bound P → ∀ z,
      joint Z a x z P t = ∑ i, z i * Z.density.form (Joint.Density.chart o a x t) (P.1,P.2,i) := by
  have ht := hx.continuousAt.tendsto
  rw [h₀] at ht
  let L := Transfer.RealArc.shrink Z
  filter_upwards [chart_series (Transfer.RealArc.atoms Z) rfl hx h₀,
    ht.eventually (Slot.sampled_entry a L rfl)] with t hs hl P hP z
  exact density_form (Transfer.RealArc.atoms Z) rfl z (Transfer.RealArc.dual Z) rfl hs hP _ L rfl hl

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
