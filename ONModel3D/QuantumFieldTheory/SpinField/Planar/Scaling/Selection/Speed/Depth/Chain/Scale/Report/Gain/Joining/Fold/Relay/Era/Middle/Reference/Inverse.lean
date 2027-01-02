module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Readings
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Dual

/-! Pair the three local readings with the measured inverse Gram matrix at the lower endpoint of this very arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference

set_option maxHeartbeats 2100000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 1536
set_option synthInstance.maxHeartbeats 260000

open Filter Meet Network Density.Graph
open Network.Flow (Frame Sphere Tuning Wide)
open Network.Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Lag.Puncture
open WordJet (Direction testNorm)
open Density.Graph.Exterior.Measured
open Density.Graph.Exterior.Measured.Gram (localize)
open Reconcile.Dynamic (dual)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Real (exp)
open scoped Topology Classical Matrix

variable {κ : Type} [Fintype κ]
    {F : Frame κ} {t : F.Tone} {N : Tuning κ} {b : Book κ}
    {x y : Point 2} {j : ℕ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s k l n P M M' : ℕ} {ξ : X} {i : Fin 2}
    {L : Space Direction →ₗ[Direction] Direction} {u v : ℤ}
    {w J : ℕ → ℝ} {o : F.Tables} {α : Wide}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Family ℕ X (Table.Map F.Tone)}
    {ε d B A H C Z : ℝ} {c : Point 2}


variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ} (S : F.Solvable ι N r o V)

open Flow.Joint.Density (bridgeMatrix)
local notation "m₀" => u + Time.index F.long (v-u) l
local notation "M₀" => Arm.inverse (bridgeMatrix F (Read.word o α R p s n ξ (m₀)) 0)

theorem observations (h : Measure.Applied w b L o α R p s ξ k M' t ε j c d B P)
    (hL : L 1 = 1) (hP : 2+2*Reconcile.Endpoint.length F ≤ P)
    (he : F.ends = b.ends) (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))
    (ha : Flow.Room.Ample F N F.bound) (hw : 0 ≤ w s) (hn : k ≤ n)
    (h₀ : Current.Price.Allowance S w M k α R p s n ξ (Limb.Axis.budget F N * A) H Z M')
    (hC : Control.Covers F C) (hB : Current.Price.amount F C * (Limb.Axis.budget F N * A) ≤ B)
    (hR : Region t y x u v l A) (i : Fin 2) :
    Current.Price.Readings F k Z H ((Limb.Axis.diagram F N u v i),(localSphere F u v x)) l
      (Limb.observation b F (localize L (y,F.tone u))) (Read.word o α R p s n ξ u) ∧
    ∀ a j, Current.Price.Comparison k Z H
      (dual b (localize L (y,F.tone u)) (F.sink (l+1) (localSphere F u v x)) a j) (M₀ a j) := by
  obtain ⟨hA,hu,hv,hl,hx⟩ := hR.located N
  have hB' : Limb.Match.reserve F * (Limb.Axis.budget F N * A) ≤ B :=
    (mul_le_mul_of_nonneg_right (le_max_left ..) (zero_le_two.trans hA)).trans hB
  refine ⟨readings S h hL hP he hf hp ha hw hn h₀ hB' hR i,?_⟩
  have hq : 2*Reconcile.Endpoint.length F ≤ P := (Nat.le_add_left _ _).trans hP
  rw [Gram.inverse,localSphere,Current.Price.located]
  exact Current.Price.quotient S he hf hC h₀ hw hn h hL hB hq hA hu hv hl hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
