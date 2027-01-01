module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Decoupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Observation

/-! Positive prices uniquely determine the bounded representative used in the physical signal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route

open Network Network.Flow MeasureTheory StatisticalMechanics Carrier Critical
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Acceleration.Support (Fiber)
open Label (State)
open Physical Physical.Stationary
open Shield.Zoom (Signed raw signedRead)
open Activation.Record (ceiling series vacuum charge)

attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {P : Reference.Sensor (Field 2) B} {μ : FieldLaw 2}
    {κ : Type} {F : Frame κ} {η θ a : Wide} {u r c C₀ C₁ : ℝ} {X : Finset Site}
    {p : ∀ S : Finset ↥A, Fiber F u r X → (↥(raw A S) → B) → ℝ}
    (D : Body (↥A) B F u r X η θ C₀ C₁)

set_option maxHeartbeats 850000 in
theorem signal_decoupled (h₀ : Balance.Track B ρ J b G)
    (hl : L.Separate) (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
      (Physical.below L i) (Physical.below L j))
    (hF : 1 ≤ F.cost) (hs : Signed P μ c p)
    (ha : η.val < a.val) (hb : a.val < θ.val) (hc : 0 < c)
    (g : (↥A → B) → ℝ) (hg : ∀ x, g x ∈ Set.Icc 0 1)
    (f : Table.Map (State (↥A) B F u r X))
    (hf : ∀ w, Slot.price F η.val w.2.val * f w = signedRead ρ.kernel g p w) :
    (D.record.tighten ha hb).Decoupled (D.signal f) c μ.toMeasure
      (TreeLaw.signals P L ρ.kernel A) g := by
  obtain ⟨f',hf',he⟩ := hs.decoupled h₀ g hl hd hg hF D.marked D.ordinary
    D.marked_priced D.ordinary_priced ha hb hc
  have hff : f = f' := Table.ext fun w => mul_left_cancel₀
    (Slot.price_pos F η.val w.2.val).ne' ((hf w).trans (hf' w).symm)
  rw [hff]
  exact he

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
