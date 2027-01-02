module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Endpoint

/-! Assemble the finite matrix expression using the same repricing transport and the original supply at all directions. -/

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

include h hs hK hf h₂ h₃ h₀ hξ in
theorem assemble {v : V → ℝ → Fin d → ℝ} (hv : Across δ v) :
    Realizes δ G u r a J.a (fun i => Seam.Actual.all (e (δ i)) Z (v i)) := by
  let x := J.down ∘ ξ
  let y := L ∘ ξ
  have hx : AnalyticAt ℝ x 0 := (J.down.analyticAt _).comp hξ
  have hy : AnalyticAt ℝ y 0 := (L.analyticAt _).comp hξ
  have he : ∀ w, Local.Repricing F G J.a a o g (fun t : ℝ => x (t • w))
      (fun t : ℝ => y (t • w)) := e
  have h₁ : G.ratio = F.ratio := by simp only [Frame.ratio,(e 0).period,(e 0).long]
  refine Realizes.sum (L := fun b i => Seam.Actual.term (e (δ i)) Z (v i) b) ?_
  intro b
  have ha := ((matrix he hx Z δ).proj b).neg
  have hh (j : Fin d) := (inside (r := r) Z J hf hξ h₀ hs b h₁ h₂ h₃ δ
    (Transfer.RealArc.lift (e 0).ends b.1) j).scale (hv.proj j)
  exact (((outside he hx hy Z hv h hs hK J.one b).add (Realizes.sum hh)).scale ha).add
      ((fixed he hy hs b δ).scale (link he hx Z hv b))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
