module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Outside

/-! Partial pricing on the lower side of the cut. Conditional on the
magnetic sample the retained prices separate from every observed
branch. No independence is asserted after averaging the field. -/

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

open Critical
open Experiment.Reading (regroup)
open Physical.Window (region chosen)
open Recovery.Layer.Band.Tree (child)

variable (P₁ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (t : Balance.Track B ρ J b G) (K : Rules B m) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)

include t in
theorem lower (hl : L.Separate)
    (ha : A ⊆ earlier L k)
    (hd : (A : Set L.Index).Pairwise (fun i j => Disjoint (below L i) (below L j)))
    (ho : ∀ z ∉ D, ∀ x ∈ A, Disjoint ((shadows hz).sites z) (below L x))
    (f : (↥A → B) → ℝ) :
    value (L := L) (entries ((regroup P₁ m).draw μ) L.leaf)
      (fun z => mixed ρ.kernel K k z.val)
      (fun y => cost (retain p D) hz y * f (A.restrict y)) =
      ∫ ω, (∏ z ∈ Dᶜ, factor P₁ ρ.kernel p hz z ω) *
        (Law.array (signals P₁ L ρ.kernel A ω)).mean f ∂μ.toMeasure := by
  rw [priced_value P₁ μ t]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [Function.comp_def,cost_eq]
  let u (x : L.State B U) := (retain p D).value (L.word b k x)
  let v (x : L.State B U) := f (stopped A b x)
  let η₀ := Cut.neutral L
  have hu : Ordered.Uses (earlier L k) u :=
    retained_uses (p := p) (b := b) (fun z _ => earlier_covers L k z.val) η₀
  have hv : Ordered.Uses (earlier L k) v :=
    fun _ _ he => congrArg f (funext fun i => common (he _ (ha i.property)))
  refine (early_mean (k := k) P₁ t K ω (fun x => u x * v x)
    (fun x y he => congrArg₂ (· * ·) (hu x y he) (hv x y he))).trans ?_
  let P := (Dᶜ).biUnion (shadows hz).sites
  let S := A.biUnion (below L)
  have hp : Closed P := by
    intro z h d
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,(shadows hz).closed i z ht d⟩
  have hs : Closed S := by
    intro z h d
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨i,hi,below_closed L i z ht d⟩
  have he : Disjoint P S := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨z,hz₀,h₁⟩ := mem_biUnion.mp hx
    obtain ⟨y,hy₀,h₂⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (ho z (mem_compl.mp hz₀) y hy₀) h₁ h₂
  have hu' : Ordered.Uses P u :=
    retained_uses (p := p) (b := b) (fun z hv d hd =>
      mem_biUnion.mpr ⟨z,mem_compl.mpr hv,(shadows hz).covers z d hd⟩) η₀
  have hv' : Ordered.Uses S v :=
    fun _ _ e => congrArg f (funext fun i =>
      common (e _ (mem_biUnion.mpr ⟨i.val,i.property,below_self ..⟩)))
  let r := fixedRows P₁ L ρ.kernel ω
  exact (Ordered.mean_mul (K := r.book t) η₀ hp.book hs.book he hu' hv').trans
    (congrArg₂ (· * ·) (Cut.price hl t r p D η₀ hz)
      ((Cut.independent hl t r η₀ hd).image.mean f))

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
