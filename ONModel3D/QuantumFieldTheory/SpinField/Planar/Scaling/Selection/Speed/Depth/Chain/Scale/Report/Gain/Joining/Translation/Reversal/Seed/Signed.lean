module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.ProjectionLaw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Signal

/-! One signed exterior table provides every charge selection of the lower experiment. The private floor is paid on the actual antichain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset MeasureTheory Reference Carrier Critical Network Network.Flow
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt)
open Shield.Zoom (Columns Signed raw signedRead)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Activation (Label)
open Activation.Record (embedWord measurable_embedWord Observes TrialSignal TrialFee Crops)
open Activation.Route (Body)
open Activation.Route.Trace (Kernels record tracked forget measurable_forget)
open Acceleration.Support (unit Fiber)
open scoped Classical Topology
attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m k : ℕ} {L : Experiment.Layout m} {T : Tilt (Word B m)} {t : ℝ}
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
    (a : Balance.Track B ρ J b G) (hl : L.Separate)
    (hz : ∀ z ∈ L.leaf, (k+1,z) ∈ (L.grow (k+1)).nodes)
    (hv : T.zone ⊆ L.leaf) {V : Finset Site} (hu : V ⊆ T.zone)
local notation "M₀" => L.grow (k+1)

variable {κ : Type} {F : Frame κ} {η θ η' θ' : Wide} {u r C₀ C₁ C₂ : ℝ}
    {A : Finset (L.grow (k+1)).Index} {g : (↥A → B) → ℝ}
    (z : B) (b₀ : Columns (Word B m) F u r θ)
    (D : Body (↥A) B F u r T.zone η θ C₀ C₁)
    (K : Kernels (↥A) B F u r T.zone η θ C₀ C₂ C₁)
    (f : Table.Map (Label.State (↥A) B F u r T.zone))
    (hg : ∀ w, g w ∈ Set.Icc 0 1)

variable {p : ∀ S : Finset ↥A, Fiber F u r T.zone → (↥(Shield.Zoom.raw A S) → B) → ℝ}
    (h₀ : η.val < η'.val) (h₁ : η'.val < θ'.val) (h₂ : θ'.val < θ.val)
    {δ δ₀ c W : ℝ}

include hg in
set_option maxHeartbeats 850000 in
theorem signed_signal
    (d : Crops (record K) tracked (Label.start z,∅,unit F u r T.zone))
    (hforget : ∀ a i w f, N.eval _ ((record K).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (D.record.run a i (forget w)) f)
    (ha : ∀ x ∈ A, ∃ y, x = Sum.inr y)
    (hd : (A : Set (M₀).Index).Pairwise fun i j => Disjoint
      (Physical.below (M₀) i) (Physical.below (M₀) j))
    (hF : 1 ≤ F.cost) (hs : Signed P μ c p) (hc : 0 < c)
    (hp : 0 < δ₀) (hw : δ₀ ≤ 1) (hk : ∀ w y, δ₀ ≤ (ρ.kernel w).mass y)
    (hDisk : T.Disk δ W) (ht : |t| < δ) (hfee : TrialFee T b₀ K h₀ h₁ h₂ δ₀ W t)
    (hf : ∀ w, Slot.price F η.val w.2.val * f w = signedRead ρ.kernel g p w)
    (he : AtDaughters P μ hz hv hu z b₀ D f (ρ := ρ) g) :
    TrialSignal T b₀ z K (D.signal f) h₀ h₁ h₂ (trialLaw P μ a hz T hl A g) V t := by
  have hl' := L.grow_separate hl (k+1)
  have hE := Activation.Route.signal_decoupled D a hl' hd hF hs h₀ (h₁.trans h₂) hc g hg f hf
  have hq := base P μ hl' a ha hd hp hw hk
  exact Activation.Record.trial_signal T b₀ z K D _ h₀ h₁ h₂ _ d hforget hE hq hg hu hDisk ht hfee
    (observe_daughters P μ a hl hz hv hu z b₀ D f hg he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
