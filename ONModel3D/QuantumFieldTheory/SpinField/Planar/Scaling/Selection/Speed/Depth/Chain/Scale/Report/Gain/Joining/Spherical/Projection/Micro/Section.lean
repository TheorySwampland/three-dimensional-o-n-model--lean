module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Reserve

/-! Sum the selected products in the enlarged norm using the original basis
coefficients. The resulting family retains every compatible scalar test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro

open Network Network.Flow Letter.Period.Magnetic
open Slot (Local Mass point)
open Critical (Spacing)
open Atlas.Column Calibration.High
open Network.Eliminate (low)
open Filter Finset
open scoped Topology Classical
open Mark (negative)
open Mark.Orbit (push)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide} [FiniteDimensional ℝ (low Q Δ p)]
    {X : Supply κ Q Δ p d u η} {t : Kit X.F u Δ η}

local notation "U" => low Q Δ p
local notation "E" => Mass X.F u

variable (c : Selected X t) (D : Spacing) (θ : Wide) (hl : Placement.loss X.F θ.val ≤ t.σ)

def source (δ : ℝ) : U →L[ℝ] Mass (charge X.F D) u :=
  ∑ i, (c.coefficient i).smulRight (reserve (c.probes i).2 D θ hl δ)

theorem source_apply (δ : ℝ) (x : U) :
    source c D θ hl δ x = ∑ i, c.coefficient i x • reserve (c.probes i).2 D θ hl δ := by
  rw [source,_root_.sum_apply]
  rfl

private theorem analytic_smul {B C : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (b : B →L[ℝ] ℝ)
    {g : ℝ → C} (hg : AnalyticAt ℝ g Δ) :
    AnalyticAt ℝ (fun z => b.smulRight (g z)) Δ :=
  ((StrongDual.smulRightL ℝ B C b).analyticAt _).comp hg

theorem analytic_source : AnalyticAt ℝ (source c D θ hl) Δ := by
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact analytic_smul (c.coefficient i)
    (analytic_reserve (c.probes i).2 D θ hl)

theorem matches_source {δ : ℝ} (hδ : |δ-Δ| ≤ t.σ) (x : U) :
    Matches η D θ (c.injection δ x) (source c D θ hl δ x) := by
  intro L R hp
  rw [Selected.injection_apply,source_apply,map_sum,map_sum,_root_.sum_apply,_root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,map_smul,_root_.smul_apply,_root_.smul_apply,
    matches_reserve (c.probes i).2 D θ hl hδ L R hp]
  rfl

theorem signed_source {δ : ℝ} (hδ : |δ-Δ| ≤ t.σ)
    (spin : U →L[ℝ] U) (h : ∀ w : E, X.m.Q (push negative w) = spin (X.m.Q w)) (x : U) :
    push negative (source c D θ hl δ x) = source c D θ hl δ (spin x) := by
  rw [source_apply,source_apply,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,negative_reserve _ D θ hl hδ,c.parity spin h,smul_smul,mul_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
