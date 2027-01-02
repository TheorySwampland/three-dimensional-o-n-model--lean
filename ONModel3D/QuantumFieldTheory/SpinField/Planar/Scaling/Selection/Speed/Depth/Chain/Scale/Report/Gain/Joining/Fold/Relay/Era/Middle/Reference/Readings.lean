module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Pair.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Arms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Price.Allowance
import Mathlib.Tactic.Linarith

/-! Read the old reference, the single arm, and their product in one local chart. The clock of the arm is relative to the original reference sphere. -/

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


structure Region (t : F.Tone) (y x : Point 2) (u v : ℤ) (l : ℕ) (A : ℝ) : Prop where
  one : 1 ≤ A
  first : |(u:ℝ)| ≤ A
  next : |(v:ℝ)| ≤ A
  length : (l:ℝ) ≤ A
  origin : QFTInfra.Foundation.radius (y-Limb.origin t) ≤ exp A
  center : QFTInfra.Foundation.radius (y+x-Limb.origin t) ≤ exp A
  left : 4*F.period^v ≤ QFTInfra.Foundation.radius x
  right : 4*F.period^v ≤ QFTInfra.Foundation.radius (x-Tile.axis (F.tone u).val)

omit [Fintype κ] in
theorem Region.located (r : Region t y x u v l A) (N : Tuning κ) :
    2 ≤ (Limb.Axis.budget F N * A) ∧ |(u:ℝ)| ≤ (Limb.Axis.budget F N * A) ∧ |((v-u:ℤ):ℝ)| ≤ (Limb.Axis.budget F N * A) ∧ (l:ℝ) ≤ (Limb.Axis.budget F N * A) ∧
    QFTInfra.Foundation.radius (y + F.period^u • ((F.tone u).val⁻¹ • x) - Limb.origin t) ≤
      exp (Limb.Axis.budget F N * A) := by
  have ha := r.one
  have hb := mul_le_mul_of_nonneg_right (Limb.Axis.two F N) (zero_le_one.trans ha)
  have hr : A ≤ (Limb.Axis.budget F N * A) := by linarith only [ha,hb]
  refine ⟨by linarith only [ha,hb],r.first.trans hr,?_,r.length.trans hr,?_⟩
  · rw [Int.cast_sub]
    exact (abs_sub ..).trans (((add_le_add r.next r.first).trans_eq (two_mul A).symm).trans hb)
  change QFTInfra.Foundation.radius (y + F.period^u • (F.period^u)⁻¹ • x - _) ≤ _
  rw [smul_inv_smul₀ (zpow_pos F.period_pos _).ne']
  exact r.center.trans (Real.exp_le_exp.mpr hr)

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {V : Flow.Family → ℝ} (S : F.Solvable ι N r o V)

theorem readings (h : Measure.Applied w b L o α R p s ξ k M' t ε j c d B P)
    (hL : L 1 = 1) (hP : 2+2*Reconcile.Endpoint.length F ≤ P)
    (he : F.ends = b.ends) (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3))
    (ha : Flow.Room.Ample F N F.bound) (hw : 0 ≤ w s) (hn : k ≤ n)
    (h₀ : Current.Price.Allowance S w M k α R p s n ξ (Limb.Axis.budget F N * A) H Z M')
    (hB : Limb.Match.reserve F * (Limb.Axis.budget F N * A) ≤ B) (hR : Region t y x u v l A) (i : Fin 2) :
    Current.Price.Readings F k Z H ((Limb.Axis.diagram F N u v i),(localSphere F u v x)) l
      (Limb.observation b F (localize L (y,F.tone u))) (Read.word o α R p s n ξ u) := by
  have hc := Limb.Axis.clear hf ha.margins hR.left hR.right i
  have hs := Limb.Axis.scope hR.one hR.first hR.next hR.origin
    (show Flow.Room.Proper F (Limb.Axis.diagram F N u v i) from ⟨hc.legal,hc.tuned⟩)
  have h₁ := Limb.Axis.prices (Limb.Match.relative h hL hf hw hn y u)
    hP he hf hp ha hR.one hB hR.first hR.next hR.length hR.origin hR.center hR.left hR.right i
  obtain ⟨hA,hu,hv,hl,hx⟩ := hR.located N
  exact Current.Price.plain hf (fun _ => hs) (ha.terminal hf hp hc) hA le_rfl hu hv hl hx
    h₀.small.1 h₀.fee h₀.large h₁ (fun a => h₀.reference u a t y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Reference
end
