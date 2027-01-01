module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Below

/-! Both the unaltered private test and a one-cell price are bounded
functions of the original single letters before the field average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open MeasureTheory StatisticalMechanics Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Frontier (Ordered)
open Frontier.Letter.Physical
open Frontier.Letter.Physical.TreeLaw (pack unpack data term)
attribute [local instance 2000] indexDecidable stopDecidable

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ} {L : Experiment.Layout m}
    {A S : Finset L.Index} {α β : ℝ}
    {H : Word B m → Law B} {x y : ↥L.leaf → Word B m}
    {f : (L.Index → B) → ℝ}
variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {r : Experiment.Rows L B}
    {η : Pattern 2 L.region}
open Critical
open Experiment.Reading (regroup)
open Recovery.Layer.Band.Tree (child)

open TreeLaw (fixedRows factor signals)
open Frontier.Letter.Physical.Window (touching touch_iff)

variable {k : ℕ} {Z : Finset Site} (P : Reference.Sensor (Field 2) B)
    (t : Balance.Track B ρ J b G)

def Draws (P : Reference.Sensor (Field 2) B) (V : Finset Site) (α β : ℝ)
    (u : Field 2 → ℝ) : Prop :=
  ∃ a : (↥V → B) → ℝ, (∀ x, a x ∈ Set.Icc α β) ∧
    ∀ ω, u ω = (Law.array (fun i : ↥V => P.read ω i.val)).mean a

include t in
theorem observation (hl : L.Separate) (hS : Closed S) (ha : A ⊆ S)
    (hd : (A : Set L.Index).Pairwise fun i j => Disjoint (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L j))
    (g : (↥A → B) → ℝ) (hg : ∀ z, g z ∈ Set.Icc α β) :
    Draws P (pixels L S) α β (fun ω => (Law.array (signals P L ρ.kernel A ω)).mean g) := by
  let f := fun w : L.Index → B => g (A.restrict w)
  have hf : Ordered.Uses S f :=
    fun _ _ he => congrArg g (funext fun i => he _ (ha i.property))
  refine ⟨fun x => integrate ρ.kernel f (extend L _ x),
    fun _ => range_integrate (fun _ => hg _),fun ω => ?_⟩
  exact ((Cut.independent hl t (fixedRows P L ρ.kernel ω) (Cut.neutral L) hd).image.mean g).symm.trans
    (sample P t hS hf rfl ω)

include t in
theorem price (hl : L.Separate) (p : Experiment.PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (z : ↥Z) :
    Draws P (pixels L ((shadows hz).sites z)) (1/2) (3/2) (factor P ρ.kernel p hz z) := by
  let i : ↥L.nodes := ⟨(k+1,z.val),hz _ z.property⟩
  let f := fun w : L.Index → B => p.factor z (data w i)
  have hf : Ordered.Uses ((shadows hz).sites z) f :=
    fun _ _ he => congrArg (p.factor z) (funext fun d =>
      he _ ((shadows hz).closed z i (below_self ..) d))
  refine ⟨fun x => integrate ρ.kernel f (extend L _ x),
    fun _ => range_integrate (fun _ => p.bounds z _),fun ω => ?_⟩
  exact (feed_mean t (fixedRows P L ρ.kernel ω) hl (Cut.neutral L) i (p.factor z)).symm.trans
    (sample P t ((shadows hz).closed z) hf rfl ω)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
