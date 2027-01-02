module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Complete

/-! Use the same four transfer rates and the same marked rate in the full physical certificate over every chosen direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter Network Network.Flow MeasureTheory
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Acceleration.Start.Transfer.RealArc (Rates Stage)
open Letter.Period.Magnetic (N)
open scoped Classical Topology NNReal

variable {V B κ ι : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : V → B} {F G : Frame κ} {T : Tuning κ} {r u K b₀ : ℝ}
    {o : F.Tables} {g : G.Tables} {a : Wide}
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    (h : Room.Ample G T K) (hs : Contact.Setup G T u) (hK : 0 ≤ K)
    (hb : Transfer.Bulk.Size G u r b₀)
    (J : Grade.Gain F o) (L : Table.Map F.Tone →L[ℝ] Table.Map G.Tone)
    {ξ : B → Table.Map F.Tone}
    (e : ∀ w : B, Local.Repricing F G J.a a o g
      (J.down ∘ (fun t : ℝ => ξ (t • w))) (L ∘ (fun t : ℝ => ξ (t • w))))
    (hf : Fit F) (h₂ : J.a * F.cost ≤ G.cost) (h₃ : G.protect = F.protect)
    (h₀ : ξ 0 = F.slice J.sheet a.width) (hξ : AnalyticAt ℝ ξ 0)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

include h hs hb hf h₂ h₃ h₀ hξ in
theorem funded_full {b : B → B →L[ℝ] (Fin d → ℝ)} (hv : AnalyticAt ℝ b 0)
    (hd : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ (C : Rates) (M : ℝ), ∀ i,
      Nonempty (Seam.Full (e (δ i)) Z hK J.one
        (fun z : ℝ => b (z • δ i) (δ i)) u r C M 0) := by
  let x := J.down ∘ ξ
  let y := L ∘ ξ
  have hx : AnalyticAt ℝ x 0 := (J.down.analyticAt _).comp hξ
  have hy : AnalyticAt ℝ y 0 := (L.analyticAt _).comp hξ
  have he : ∀ w, Local.Repricing F G J.a a o g (fun t : ℝ => x (t • w))
      (fun t : ℝ => y (t • w)) := e
  have ha := Across.velocity δ hv
  obtain ⟨C,hC⟩ := stage he hx hy Z ha h hs hK J.one hb hd
  obtain ⟨D,hD,hL,hV⟩ := assemble (r := r) Z h hs hK J L e hf h₂ h₃ h₀ hξ ha
  obtain ⟨M,hM,hm⟩ := hD.kernel hd (fun i t => (hL i t).normal)
  refine ⟨C,M,fun i => ?_⟩
  obtain ⟨ρ,hρ,⟨d₀⟩⟩ := hm i
  exact ⟨⟨(hC i).some,D i,ρ,hρ,hM,by rw [norm_zero]; exact hρ,d₀,hL i,(hV i).self_of_nhds,
    (Stage.admissible (e (δ i)) Z _).and (hV i)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
