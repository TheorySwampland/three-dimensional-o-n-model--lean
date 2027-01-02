module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Plan

/-! Fix the contact, drift, shell and bulk rates before the direction is chosen. All four series are evaluated at the original center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer (Pair Values)
open Letter.Period.Magnetic (N)
open scoped Classical Topology NNReal

variable {V B κ : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {δ : V → B} {F G : Frame κ} {T : Tuning κ} {c r u K : ℝ}
    {o : F.Tables} {g : G.Tables} {a : Wide}
    {x : B → Table.Map F.Tone} {y : B → Table.Map G.Tone}
    (e : ∀ w : B, Local.Repricing F G c a o g
      (fun t : ℝ => x (t • w)) (fun t : ℝ => y (t • w)))
    (hx : AnalyticAt ℝ x 0) (hy : AnalyticAt ℝ y 0)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (Z : F.Solvable ι T d o W)
    {v : V → ℝ → Fin d → ℝ} (hv : Across δ v)

open Transfer.RealArc (Rates Stage shell_law bulk_law)

variable [Nonempty κ] {b : ℝ}

include hx hy hv in
theorem stage (h : Room.Ample G T K) (hs : Contact.Setup G T u)
    (hK : 0 ≤ K) (hc : 1 ≤ c) (hb : Transfer.Bulk.Size G u r b)
    (hd : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ C : Rates, ∀ i, Nonempty (Stage (e (δ i)) Z hK hc (v i) C 0) := by
  obtain ⟨C,_,hp⟩ := plan (u := fun i => Contact.drive Z.motor (e (δ i)) (v i))
    (drive e hx Z hv) hd
  obtain ⟨D,hD,hd'⟩ := (drift e hx Z hv).vector hd
  obtain ⟨L,hL,hl⟩ := (annulus e hx hy Z hv hK hc).kernel hd
    (fun i t => (shell_law (r := r) (e (δ i)) Z hK hc (v i) h hs t).normal)
  obtain ⟨M,hM,hm⟩ := (bulk e hx hy Z hv hc K).kernel hd
    (fun i t => (bulk_law (e (δ i)) Z hc (v i) h hs hb t).normal)
  refine ⟨⟨C,D,L,M⟩,fun i => ?_⟩
  obtain ⟨R,hR,⟨dr⟩⟩ := hd' i
  obtain ⟨S,hS,⟨sh⟩⟩ := hl i
  obtain ⟨U,hU,⟨bu⟩⟩ := hm i
  exact ⟨⟨(hp i).some,hD,hL,hM,R,S,U,by rw [norm_zero]; exact hR,
    by rw [norm_zero]; exact hS,by rw [norm_zero]; exact hU,dr,sh,bu⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
