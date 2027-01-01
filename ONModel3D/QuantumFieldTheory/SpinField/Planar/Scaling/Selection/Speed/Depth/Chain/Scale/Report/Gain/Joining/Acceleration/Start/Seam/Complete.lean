module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Natural
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.JointWidth

/-! Select the marked and unmarked rows simultaneously at every sufficiently small center. Both use the actual high and ordinary readings on the same arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

open Transfer (Values)
open Transfer.RealArc (Stage Rates)
open Precision.Seed (Bare)
open Network.Volume (Space)

variable {G : Frame κ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Local.Repricing F G c a₀ o g x y}

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {Z : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {H b t M : ℝ}
    {θ : Wide} {C : Rates} {E : Set (Flow.Family × Space)}

structure Full (e : Local.Repricing F G c a₀ o g x y) (Z : F.Solvable ι T d o W)
    (hK : 0 ≤ K) (hc : 1 ≤ c) (v : ℝ → Fin d → ℝ)
    (u r : ℝ) (C : Rates) (M t : ℝ) where
  stage : Stage e Z hK hc v C t
  D : ℝ → Operator
  ρ : ℝ≥0
  positive : 0 < ρ
  one : 1 ≤ M
  near : ‖t‖ < (ρ:ℝ)
  expansion : Expansion D M ρ t
  law : ∀ z, Law G u r a₀ (D z)
  base : Accepts G u r a₀ c (D 0) (Actual.all e Z v 0)
  local_read : ∀ᶠ z in 𝓝 t, Stage.Admissible e Z v z ∧
    Accepts G u r a₀ c (D z) (Actual.all e Z v z)

variable (Z : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (h : Ample G T K)
    (hs : Start.Contact.Setup G T u) (hK : 0 ≤ K) (hb : Transfer.Bulk.Size G u r b)

include h hs hb in
theorem full (hv : AnalyticAt ℝ v 0)
    (J : Grade.Gain F o) {ξ : ℝ → Table.Map F.Tone}
    (e : Local.Repricing F G J.a a₀ o g (J.down ∘ ξ) y)
    (hf : Fit F) (h₂ : G.cost = J.a * F.cost) (h₃ : G.protect = F.protect)
    (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice J.sheet a₀.width) :
    ∃ C : Rates, ∃ M : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), Nonempty (Full e Z hK J.one v u r C M t) := by
  obtain ⟨C,hC⟩ := Transfer.RealArc.stage e Z hK J.one v h hs hb hv
  obtain ⟨B,M,hM,ρ,hρ,hL,hV,hT⟩ := Actual.operator (r := r) Z v h hs hK hv J e hf h₂ h₃ hξ h₀
  refine ⟨C,M,?_⟩
  filter_upwards [hC,hT,eventually_eventually_nhds.mpr
    ((Stage.admissible e Z v).and hV)] with t h₁ ht hz
  exact ⟨⟨h₁.some,B,ρ,hρ,hM,ht.1,ht.2.some,hL,hV.self_of_nhds,hz⟩⟩

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
