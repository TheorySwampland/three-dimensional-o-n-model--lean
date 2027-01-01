module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Target

/-! Collapse every earlier level, retaining the exact word at each
priced location. Cropping the short tree and cropping the full
restart give identical vectors, including all price inputs. -/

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

open Physical.Window (region bridge place)
variable {Λ : Finset Site} {j : ℕ}

def crop (L : Experiment.Layout m) (j : ℕ) (y : (L.grow (j+1)).Index → B) :
    L.Index → B
  | .inl (z,d) => data y ⟨(j+1,z.val),(L.priced j z.val).mpr z.property⟩ d
  | .inr z => y (place (L.embedding j) z)

omit [Fintype B] [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem crop_project (L : Experiment.Layout m) (Λ : Finset Site) (hk : j < k)
    (b : U → B) (w : ((region L Λ).grow (k+1)).State B U) :
    crop L j (extract (L := region (L.grow (j+1)) Λ) b ((bridge L Λ hk).project b w)) =
      extract (L := region L Λ) b (((region L Λ).embedding k).project b w) := by
  have he : k-j-1+1+j = k := by omega
  funext i
  rcases i with ⟨z,d⟩|z
  · let R := region (L.grow (j+1)) Λ
    have hz : (j+1,z.val) ∈ R.nodes := (L.priced j z.val).mpr z.property
    have hw := (bridge L Λ hk).word (b := b) w hz
    rw [he] at hw
    exact congrFun ((feed_succ (L := R) (b := b) ((bridge L Λ hk).project b w) hz).trans hw) d
  have hh : (bridge L Λ hk).embed ((L.embedding j).embed z) =
      ((region L Λ).embedding k).embed z :=
    Subtype.ext (Prod.ext (by change k-j-1+1+(j+1+z.val.1) = k+1+z.val.1; omega) rfl)
  exact congrArg (fun i => b (w (.inr i))) hh

def rawCost (p : PricesAt B m Z) (hZ : Z ⊆ L.leaf) (y : L.Index → B) :=
  ∏ z : ↥Z, p.factor z (root y ⟨z.val,hZ z.property⟩)

omit [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem crop_cost (p : PricesAt B m Z) (hZ : Z ⊆ L.leaf) (y : (L.grow (j+1)).Index → B) :
    rawCost p hZ (crop L j y) =
      cost p (k := j) (fun z h => (L.priced j z).mpr (hZ h)) y := rfl

omit [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem represented {A : Finset (L.grow (j+1)).Index}
    (hh : ∀ x ∈ A, j+2 ≤ (L.grow (j+1)).level x) :
    ∀ x ∈ A, ∃ z, place (L.embedding j) z = x := by
  intro x hx
  have hu := hh x hx
  rcases x with x|⟨⟨i,z⟩,hz⟩
  · change j+2 ≤ 0 at hu
    omega
  change j+2 ≤ i+1 at hu
  have he : j+1+(i-(j+1)) = i := by omega
  have hi := (L.node_iff (j+1) (i-(j+1)) z).mp (by rwa [he])
  exact ⟨⟨_,hi⟩,congrArg Sum.inr (Subtype.ext (Prod.ext he rfl))⟩

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
