module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Unfreeze
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restricted

/-! The previous shells lie outside all active visits and every final cut. Adding those shells enlarges the long record alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Spot

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Bounded Ordered)
open Raw (Draw Evidence Weight)
open Experiment (Layout)
open Recovery.Letter (Word)
open Sensor (board)
open History (Stage Disclosure)
open March (Zone Inside Closed Legal)
open Shield.Lattice (Mesh Space)
open Delete (Neutral)
open scoped Classical ENNReal

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B} {σ : Sensor L}
    {s : List (Stage (Word B m × U))}
    {T : Type} [Fintype T] {q : T → Spot L s.length}
    {D : Frontier.Layout T} {P : Finset L.Index}
    {r₀ k : ℕ} {c R : ℝ} {M : Mesh T R k} {p : ScaleMap M c r₀}
    {Z : Zone M.balls} {θ r l : ℝ} {I O : Finset Site} {Q : Ports (L.State B U)}
    {u : Scope (board σ b)} {a : Draw L.region (L.State B U)}
    {g : Restricted q σ b Z D r l Q I O P}

structure Earlier (g : Restricted q σ b Z D r l Q I O P)
    (u : Scope (board σ b)) : Prop where
  visit : ∀ i, Z.use i → l < dist Z.z (M.center i) →
    dist Z.z (M.center i) ≤ Z.outer + M.radius i/30 →
    u.Outside (q i).raw (q i).tree
  cut : ∀ h, Legal Z r h → Closed Z h → (∀ p, dist Z.z p ≤ l → Inside Z h p) →
    u.Outside (g.position.raw h) (g.position.atoms h)

omit [Fintype T] in
theorem Earlier.schedule (h : Earlier g u) {F : Evidence (L.State B U)}
    (hh : Schedule q σ b Z D l F F) :
    Schedule q σ b Z D l (u.prior F) F := by
  constructor
  intro i hi hd ho
  have v := hh.visit i hi hd ho
  exact ⟨(h.visit i hi hd ho).access v.access,v.previous,v.mothers,v.past⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Spot
end
