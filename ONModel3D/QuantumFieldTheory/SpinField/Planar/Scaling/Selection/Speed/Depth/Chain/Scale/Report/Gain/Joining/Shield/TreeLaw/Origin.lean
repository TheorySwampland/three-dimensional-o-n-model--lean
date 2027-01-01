module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Unroll

/-! The input to a short tree reads the original sensors at the
requested distance below the price layer. Later private corrections
leave all these readings unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace TreeLaw

variable {η : Pattern 2 L.region}

open Physical.Window (shortRows region)
open Recovery.Layer.Band.Tree (child)
open Experiment (Rows Sample)
variable {Λ : Finset Site} {j : ℕ}

def source (v : Rows L B) (H : Word B m → Law B) (k j : ℕ)
    (σ : SpinConfiguration 2) (z : Site) :=
  v.output H (read L.region σ) (k-j-1) z

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem root_eq (L : Experiment.Layout m) (Λ : Finset Site) (j k : ℕ)
    (v : Rows ((region L Λ).grow (k+1)) B) (H : Word B m → Law B)
    (σ : SpinConfiguration 2) (z : ↥(L.grow (j+1)).leaf) (d : ↥(box m)) :
    (shortRows L Λ j k v H).sensor z d (read Λ σ) =
      source v H k j σ (child m z.val d) := by
  change v.output H (Experiment.Layout.coercePattern ((region L Λ).region_eq _).symm (read (region L Λ).region σ))
    (k-j-1) (((region L Λ).grow (k+1)).down (k-j-1) z.val d) = _
  rw [Experiment.Layout.coerce_read,(region L Λ).below (show k-j-1 < k+1 by omega)]
  rfl

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem origin (ν : ProbabilityMeasure (SpinConfiguration 2)) (L : Experiment.Layout m)
    (Λ : Finset Site) (j k : ℕ) (v : Rows ((region L Λ).grow (k+1)) B)
    (H : Word B m → Law B) (x : ↥(L.grow (j+1)).leaf → Word B m) :
    moment ν (shortRows L Λ j k v H) x =
      ∫ σ, ∏ z : ↥(L.grow (j+1)).leaf, ∏ d, (source v H k j σ (child m z.val d)).mass (x z d)
        ∂ν.toMeasure := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  refine prod_congr rfl fun z _ => prod_congr rfl fun d _ => ?_
  exact congrArg (fun p => Law.mass p (x z d)) (root_eq L Λ j k v H σ z d)

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem raw (a : Experiment.Sample B m) (H : Word B m → Law B)
    (K : ℕ → Site → Word B m → Law B) (j : ℕ) :
    source (a.restart H K).rows H a.depth j = a.rawReader H (j+1) := by
  funext σ z
  change ((a.bottom H).original H a.depth |>.replace a.depth K).output H
    (read _ σ) (a.depth-j-1) z = _
  rw [Rows.replace_output _ _ (by omega),Nat.sub_sub]
  have he : (a.bottom H).original H a.depth = a.bottom H := by
    simp [Rows.original,Experiment.Sample.bottom,Experiment.Readers.rows]
  rw [he]
  rfl

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
