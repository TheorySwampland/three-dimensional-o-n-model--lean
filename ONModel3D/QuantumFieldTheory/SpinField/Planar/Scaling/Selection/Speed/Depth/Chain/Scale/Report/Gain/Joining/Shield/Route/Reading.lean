module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Route.Body
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Decoupled
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Stationary.Measured.Observation

/-! Feed one normal signed table into the actual stopped experiment. The empty support and the nonempty readings use the same field representative. -/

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
    (D : Body (↥A) B F u r X η θ C₀ C₁) (z : B) {t : ℝ}
    {n d : ℕ} {δ y r₀ : ℝ} {v : ((↥A → B) → ℝ) → ℝ}

def observed (D : Body (↥A) B F u r X η θ C₀ C₁) (z : B)
    (f : Table.Map (State (↥A) B F u r X)) (t : ℝ) :=
  series (D.signal f) θ (vacuum θ (Body.initial (↥A) z F u r X)) t

set_option maxHeartbeats 850000 in
theorem evaluation (h₀ : Balance.Track B ρ J b G)
    (hl : L.Separate) (hd : (A : Set L.Index).Pairwise fun i j => Disjoint
      (Physical.below L i) (Physical.below L j))
    (hF : 1 ≤ F.cost) (hs : Signed P μ c p)
    (ha : η.val < a.val) (hb : a.val < θ.val) (hc : 0 < c)
    (hx : X.card ≤ n) (ht : 2*charge (C₀+C₁) δ a θ*|t| ≤ r₀)
    (he : ∀ g : (↥A → B) → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
      ∀ f : Table.Map (State (↥A) B F u r X),
      (∀ w, Slot.price F η.val w.2.val * f w = signedRead ρ.kernel g p w) →
      Measured.Resolved (v g) (observed D z f t) (ceiling θ) r₀ n
        (mean P μ ρ.kernel A g) (Pairing.exponent F a c) y d) :
    Measured.Evaluation P μ ρ.kernel A v δ (Pairing.exponent F a c) (ceiling θ) r₀ y d n := by
  intro g hg
  obtain ⟨f,hf,he'⟩ := hs.decoupled h₀ g hl hd hg hF D.marked D.ordinary
    D.marked_priced D.ordinary_priced ha hb hc
  exact ⟨κ,State (↥A) B F u r X,inferInstance,F,a,θ,C₀+C₁,c,t,X,D.record.tighten ha hb,
    D.signal f,Body.initial (↥A) z F u r X,rfl,rfl,Or.inl he',(D.vacant z).1,(D.vacant z).2,
    hx,ht,he g hg f hf⟩

end Activation.Route

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
