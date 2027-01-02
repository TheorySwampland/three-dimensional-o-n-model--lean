module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Paired
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Arc.Surface.Extension.Series

/-! For a fixed complex extension, recover a common absolute radius for any real table presenting its values. Only the norm prefactor uses the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology
variable {κ I Z : Type} {F : Frame κ} {M : Model F} {m n k h₀ : ℕ}
    {η θ : Wide} {B : ℝ}
local notation "W" => Surface.State I Z M m

open Filter Metric
open Residue (Expands)
open Translation (jet jet_series jet_le)
open Shield.Frontier.Letter.Activation.Record.Arc.Surface.Extension
variable {E : Type} [MeasurableSpace E] {r t : ℝ}
    {f : E → Curve r} {R : ℝ → Table.Map E}
    (hr : 0 < r) (ha : AnalyticAt ℝ R 0)
    (he : ∀ x : ℝ, |x| < r/2 → ∀ w, R x w = read x (f w))
    (hb : ∀ w, ∀ z ∈ domain r, ‖point z (f w)‖ ≤ B)

include hr ha he

theorem coordinate (w : E) (j : ℕ) :
    coeff 0 R j w = jet (f w).val j := by
  have hd : DifferentiableOn ℂ (f w).val (ball 0 r) := (regular (f w)).differentiableOn
  have h : Expands (fun x => read x (f w)) (jet (f w).val) := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hr] with x hx
    refine (jet_series hd (show |x| < r by simpa [Real.norm_eq_abs] using hx)).congr_fun
      fun _ => mul_comm _ _
  have h₁ := (expands ha).map (Table.eval w)
  refine congrFun (h₁.unique h ?_) j
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (half_pos hr)] with x hx
  change R (0+x) w = _
  rw [zero_add]
  exact he x (by simpa [Real.norm_eq_abs] using hx) w

include hb

theorem uniform_bound (j : ℕ) : ‖coeff 0 R j‖ ≤ |B|/(r/2)^j := by
  refine (Table.norm_le (div_nonneg (abs_nonneg _) (pow_nonneg (half_pos hr).le _))).mpr
    fun w => ?_
  have hd : DifferentiableOn ℂ (f w).val (ball 0 r) := (regular (f w)).differentiableOn
  rw [coordinate hr ha he w j,Real.norm_eq_abs]
  exact jet_le hd (half_pos hr) (half_lt_self hr) (fun z hz => (hb w z
    ((closedBall_subset_ball (half_lt_self hr)) (sphere_subset_closedBall hz))).trans
      (le_abs_self _)) j

theorem uniform_series (ht : |t| < r/2) :
    HasSum (fun j => t^j • coeff 0 R j) (R t) ∧
      Summable (fun j => ‖t^j • coeff 0 R j‖) := by
  have hp := half_pos hr
  have hq : ‖t‖/(r/2) < 1 := (div_lt_one hp).mpr (by rwa [Real.norm_eq_abs])
  have hs : Summable fun j => ‖t^j • coeff 0 R j‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) hp.le) hq).mul_left |B|)
    intro j
    rw [norm_smul,norm_pow,div_pow,← mul_div_assoc,mul_comm |B|,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (uniform_bound hr ha he hb j) (pow_nonneg (norm_nonneg _) _)
  refine ⟨?_,hs⟩
  have hx := hs.of_norm.hasSum
  suffices hh : (∑' j, t^j • coeff 0 R j) = R t by rwa [hh] at hx
  refine Table.ext fun w => ?_
  rw [he t ht w]
  have hd : DifferentiableOn ℂ (f w).val (ball 0 r) := (regular (f w)).differentiableOn
  refine ((Table.eval w).hasSum hx).unique ?_
  refine (jet_series hd (ht.trans (half_lt_self hr))).congr_fun fun j => ?_
  rw [map_smul,smul_eq_mul]
  rw [Table.eval_apply,coordinate hr ha he w j,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
