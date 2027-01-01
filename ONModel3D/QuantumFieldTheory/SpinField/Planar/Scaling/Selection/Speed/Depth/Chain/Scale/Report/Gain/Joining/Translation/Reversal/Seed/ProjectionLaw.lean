module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Residual.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Actual

/-! The exact physical word placement computes the signed marginal at the original private probe. Only the retained positions have to be placed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset MeasureTheory Reference Carrier Critical Network Network.Flow
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Translation (Tilt)
open Shield.Zoom (Columns)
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

def AtDaughters (g : (↥A → B) → ℝ) : Prop :=
  ∀ Y (hy : Y ⊆ V) (x : ↥Y → Word B m), N.eval _ (b₀.placed Y x)
    (N.pre (embedWord (↥A) z (hy.trans hu)) (measurable_embedWord z (hy.trans hu))
      (D.record.seed f θ)) =
    ∫ ω, (∏ i : ↥Y, (daughterLaw ρ.kernel (fixedRows P (M₀) ρ.kernel ω) (Cut.neutral (M₀))
      ⟨(k+1,i.val),hz _ (hv (hu (hy i.property)))⟩).mass (x i)) *
        fieldTest P ρ.kernel A g ω ∂μ.toMeasure

include hg in
theorem observe_daughters (he : AtDaughters P μ hz hv hu z b₀ D f (ρ := ρ) g) :
    Observes T b₀ z (D.signal f) V (trialLaw P μ a hz T hl A g) := by
  refine Activation.Record.observes T b₀ z D _ f hu ?_
  intro Y hy x
  rw [trialLaw,projected_mass P μ a (L.grow_separate hl _) hz
    (integrable_test P μ a (L.grow_separate hl _) hg) hv (hy.trans hu)]
  exact he Y hy x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
