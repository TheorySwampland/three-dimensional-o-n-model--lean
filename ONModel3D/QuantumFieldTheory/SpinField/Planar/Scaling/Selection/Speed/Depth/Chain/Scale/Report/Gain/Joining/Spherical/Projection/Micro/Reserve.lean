module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro.Boxes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Action

/-! For each selected finite product retain an analytic version with the larger budget. -/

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

variable {n : ℕ} (b : Packet X t n) (D : Spacing) (θ : Wide)
    (hl : Placement.loss X.F θ.val ≤ t.σ)

def reserve (δ : ℝ) : Mass (charge X.F D) u :=
  (∏ i, (X.F.ends.unit.val / (b.box.scale i).val)^Δ) •
    (boxes b.box D).product θ X.h.fit.one X.h.upper
      (fun i => (charged t D θ hl).mode (b.color i) (b.frequency i).val δ)

theorem analytic_reserve : AnalyticAt ℝ (reserve b D θ hl) Δ := by
  have h : AnalyticAt ℝ (fun δ i =>
      (charged t D θ hl).mode (b.color i) (b.frequency i).val δ) Δ :=
    AnalyticAt.pi fun i => (charged t D θ hl).analytic _ _
  exact (analyticAt_const (v := ∏ i, (X.F.ends.unit.val / (b.box.scale i).val)^Δ)).smul
    (((boxes b.box D).product θ X.h.fit.one X.h.upper).analyticAt.comp h)

theorem matches_reserve {δ : ℝ} (hδ : |δ-Δ| ≤ t.σ) :
    Matches η D θ (b.mass δ) (reserve b D θ hl δ) := by
  have hh := matches_product b.box X.h.fit.one X.h.upper _ _
    (fun i => mode_matches t D θ hl (b.color i) (b.frequency i).val hδ)
  intro L R hp
  rw [Packet.mass,Atlas.Column.group,reserve,map_smul,map_smul,_root_.smul_apply,
    _root_.smul_apply,hh L R hp]

theorem negative_reserve {δ : ℝ} (hδ : |δ-Δ| ≤ t.σ) :
    push negative (reserve b D θ hl δ) = ((-1:ℝ)^n) • reserve b D θ hl δ := by
  have hd : |δ-Δ| ≤ (charged t D θ hl).σ := hδ
  rw [reserve,map_smul,product_sign θ (boxes b.box D) X.h.fit.one X.h.upper]
  simp_rw [(charged t D θ hl).mode_negative _ _ hd]
  have h := ((boxes b.box D).product θ X.h.fit.one X.h.upper).map_smul_univ
    (fun _ => (-1:ℝ)) (fun i => (charged t D θ hl).mode (b.color i) (b.frequency i).val δ)
  simp only [neg_one_smul,prod_const,card_univ,Fintype.card_fin] at h
  rw [h,smul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Micro
end
