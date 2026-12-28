module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Majorant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Visit.Along
import Mathlib.Analysis.Normed.Module.Convex

/-! Use the same strong table ball for the domains of all restricted response operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart

open Filter Set Selection.Path
open Residue (ReferenceData)
open scoped Topology

variable {X E V U G : Type*} {T : ℝ → Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {S : ReferenceData X E V U T} {ρ K : ℝ}
    {F : ∀ r s, T s → E →L[ℝ] T r} {B : T 1 → E →L[ℝ] E}

def operator (S : ReferenceData X E V U T) (ρ : ℝ)
    (F : ∀ r s, T s → E →L[ℝ] T r) (B : T 1 → E →L[ℝ] E) : Operator E T where
  domain s := Metric.ball (S.R s (S.L (S.Z 0))) ρ
  convex _ _ := convex_ball _ _
  response := F
  feedback := B

theorem operator_bounds [CompleteSpace E] [∀ η, CompleteSpace (T η)]
    (hF : ∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioo 0 r,
      Majorant (F r s) (S.R s (S.L (S.Z 0))) ρ (K / (r-s)))
    (hB : Majorant B (S.R 1 (S.L (S.Z 0))) ρ K) :
    (operator S ρ F B).Bounds (4*K) := by
  constructor
  · intro r hr s hs z hz
    rw [mul_div_assoc]
    exact (hF r hr s hs).derivative hz
  exact fun _ hz => hB.derivative hz

theorem interior (S : ReferenceData X E V U T) {z : V} (hz : z ∈ Metric.ball (S.Z 0) ρ)
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) :
    S.R s (S.L z) ∈ Metric.ball (S.R s (S.L (S.Z 0))) ρ := by
  rw [Metric.mem_ball,dist_eq_norm,← map_sub,← map_sub]
  rw [Metric.mem_ball,dist_eq_norm] at hz
  calc
    _ ≤ ‖S.R s‖ * ‖S.L (z - S.Z 0)‖ := (S.R s).le_opNorm _
    _ ≤ ‖S.L (z - S.Z 0)‖ := mul_le_of_le_one_left (norm_nonneg _) (S.rows s hs).1
    _ ≤ ‖S.L‖ * ‖z - S.Z 0‖ := S.L.le_opNorm _
    _ ≤ ‖z - S.Z 0‖ := mul_le_of_le_one_left (norm_nonneg _) S.contract
    _ < ρ := hz

theorem compatible (hρ : 0 < ρ)
    (h : ∀ᶠ z in 𝓝 (S.Z 0), (∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Ioo 0 r,
      (S.R r).comp (S.W z) = F r s (S.R s (S.L z))) ∧
      S.D z = B (S.R 1 (S.L z))) :
    ∀ᶠ z in 𝓝 (S.Z 0), S.Compatible (operator S ρ F B) z := by
  filter_upwards [Metric.ball_mem_nhds _ hρ,h] with z hz he
  exact ⟨fun _ hs => interior S hz hs,he.1,he.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart
end
