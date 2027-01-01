module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Complete

/-! Expand the corrected physical law at each nearby center and retain the original full insertion witness. -/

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

variable (Z : F.Solvable ι T d o W) (v : ℝ → Fin d → ℝ) (h : Ample G T K)
    (hs : Start.Contact.Setup G T u) (hK : 0 ≤ K) (hb : Transfer.Bulk.Size G u r b)

include h hs hb in
theorem funded_full (hv : AnalyticAt ℝ v 0)
    (J : Grade.Gain F o) {ξ : ℝ → Table.Map F.Tone}
    (e : Local.Repricing F G J.a a₀ o g (J.down ∘ ξ) y)
    (hf : Fit F) (h₂ : J.a * F.cost ≤ G.cost) (h₃ : G.protect = F.protect)
    (hξ : AnalyticAt ℝ ξ 0) (h₀ : ξ 0 = F.slice J.sheet a₀.width) :
    ∃ C : Rates, ∃ M : ℝ, ∀ᶠ t in 𝓝 (0:ℝ), Nonempty (Full e Z hK J.one v u r C M t) := by
  obtain ⟨C,hC⟩ := Transfer.RealArc.stage e Z hK J.one v h hs hb hv
  obtain ⟨B,hB,hL,hV⟩ := Actual.funded_realizes (r := r) Z v h hs hK hv J e hf h₂ h₃ hξ h₀
  obtain ⟨M,hM,ρ,hρ,hT⟩ := arc hB hL
  refine ⟨C,M,?_⟩
  filter_upwards [hC,hT,eventually_eventually_nhds.mpr
    ((Stage.admissible e Z v).and hV)] with t h₁ ht hz
  exact ⟨⟨h₁.some,B,ρ,hρ,hM,ht.1,ht.2.some,hL,hV.self_of_nhds,hz⟩⟩

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
