module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Fixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Uniform

/-! Transfer all the bounded requests with one restart depth. The
choice of which sets are actually queried may still depend on the
entire physical trial at the chosen depth. -/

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

namespace Window

open Filter

variable {ι : Type*} {l : Filter ι} {j a : ℕ} {c ε : ℝ}
    {W : ι → Finset Site} {depth : ι → ℕ} {rows : ∀ i, Experiment.Rows ((region L (W i)).grow (depth i + 1)) B}

def Match (ν : ProbabilityMeasure (SpinConfiguration 2)) (t : Balance.Track B ρ J b G)
    (l : Filter ι) (L : Experiment.Layout m) (W : ι → Finset Site) (depth : ι → ℕ)
    (rows : ∀ i, Experiment.Rows ((region L (W i)).grow (depth i + 1)) B)
    (p : PricesAt B m Z) (j : ℕ) (χ : ℝ) (i : ι)
    (D : Finset ↥Z) (A : Finset ((region L (W i)).grow (depth i + 1)).Index) (δ : ℝ) :=
  ∃ h : j < depth i, Limit ν t l (L.grow (j+1)) W (fun b => shortRows L (W b) j (depth b) (rows b) ρ.kernel)
    p j D (chosen (L := region (L.grow (j+1)) (W i)) (bridge L (W i) h) A) δ χ

def Available (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (l : Filter ι) (L : Experiment.Layout m) (W : ι → Finset Site) (depth : ι → ℕ)
    (rows : ∀ i, Experiment.Rows ((region L (W i)).grow (depth i + 1)) B)
    (p : PricesAt B m Z) (j a : ℕ) (c ε χ : ℝ) (i : ι) :=
  ∀ D A δ, δ ∈ budgets a c ε → 0 < δ →
    (∀ x ∈ A, depth i + 1 ≤ ((region L (W i)).grow (depth i + 1)).level x + j) →
    Match ν t l L W depth rows p j χ i D A δ →
    estimate hν t (rows i) (restore (rows i) ∅ ρ.kernel) p (depth i) D A δ χ

theorem available (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (rows : ∀ i, Experiment.Rows ((region L (W i)).grow (depth i + 1)) B)
    (p : PricesAt B m Z) (hl : L.Separate) (hz : Z ⊆ L.leaf)
    (hχ : 0 ≤ χ) (hu : χ ≤ 1)
    (hr : ∀ᶠ i in l, Unpriced ρ (rows i) (depth i))
    (j a : ℕ) (c ε : ℝ) :
    ∀ᶠ i in l, Available hν t l L W depth rows p j a c ε χ i := by
  have ht := uniform hν t l (L.grow (j+1)) W (fun i => shortRows L (W i) j (depth i) (rows i) ρ.kernel)
    p (L.grow_separate hl _) (j := j) (fun z h => (L.priced j z).mpr (hz h)) hχ hu a c ε
  filter_upwards [ht,hr] with i hi hri
  intro D A δ hd he ha hm
  obtain ⟨h,hm⟩ := hm
  exact fixed L (W i) hl h ha hz hri (hi D _ δ hd he hm)

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
