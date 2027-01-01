module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Placed

/-! A single signed reading works for every retained price selection. Choose the bounded representative at the original width from the signed measurement. -/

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
set_option maxHeartbeats 1200000 in
theorem measured_signal
    (d : Crops (record K) tracked (Label.start z,∅,unit F u r T.zone))
    (hforget : ∀ a i w f, N.eval _ ((record K).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (D.record.run a i (forget w)) f)
    (ha : ∀ x ∈ A, ∃ y, x = Sum.inr y)
    (hd : (A : Set (M₀).Index).Pairwise fun i j => Disjoint
      (Physical.below (M₀) i) (Physical.below (M₀) j))
    (hF : 1 ≤ F.cost) (hs : Signed P μ c p) (hc : 0 < c)
    (hp : 0 < δ₀) (hw : δ₀ ≤ 1) (hk : ∀ w y, δ₀ ≤ (ρ.kernel w).mass y)
    (hDisk : T.Disk δ W) (ht : |t| < δ) (hfee : TrialFee T b₀ K h₀ h₁ h₂ δ₀ W t)
    (he : ∀ Y (hy : Y ⊆ V) (x : ↥Y → Word B m) (v : Table.Map (Fiber F u r Y)),
      (∀ w, Slot.price F θ.val w.val * v w =
        signedRead ρ.kernel g p (embedWord (↥A) z (hy.trans hu) w)) →
      N.eval _ (b₀.placed Y x) v =
        ∫ ω, (∏ i : ↥Y, (daughterLaw ρ.kernel (fixedRows P (M₀) ρ.kernel ω) (Cut.neutral (M₀))
          ⟨(k+1,i.val),hz _ (hv (hu (hy i.property)))⟩).mass (x i)) *
            fieldTest P ρ.kernel A g ω ∂μ.toMeasure) :
    ∃ f : Table.Map (Label.State (↥A) B F u r T.zone),
      (∀ w, Slot.price F η.val w.2.val * f w = signedRead ρ.kernel g p w) ∧
      TrialSignal T b₀ z K (D.signal f) h₀ h₁ h₂ (trialLaw P μ a hz T hl A g) V t := by
  obtain ⟨f,hf,_⟩ := hs.decoupled a g (L.grow_separate hl _) hd hg hF D.marked D.ordinary
    D.marked_priced D.ordinary_priced h₀ (h₁.trans h₂) hc
  refine ⟨f,hf,signed_signal P μ a hl hz hv hu z b₀ D K f hg h₀ h₁ h₂ d hforget ha hd hF hs hc
    hp hw hk hDisk ht hfee hf ?_⟩
  exact at_daughters_of_placed P μ hz hv hu z b₀ D f (h₀.trans (h₁.trans h₂)).le hf he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
