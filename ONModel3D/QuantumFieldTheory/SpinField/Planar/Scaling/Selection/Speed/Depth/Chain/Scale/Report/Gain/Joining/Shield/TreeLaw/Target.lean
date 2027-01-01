module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Pass

/-! Record the remaining comparison entirely on the fixed finite
letter tree. The real coefficients at that tree are used for all
private restart depths and every test in a request. -/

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

open Filter
open Physical.Window (region)
open scoped Topology

open Physical.Window (shortRows bridge chosen Available Match Certificate)
open Layer (Spot Room ScaleMap)

variable {ι : Type*} {l : Filter ι} {j a : ℕ} {c ε : ℝ}
    {W : ι → Finset Site} {depth : ι → ℕ}
    {rows : ∀ i, Experiment.Rows ((region L (W i)).grow (depth i + 1)) B}
    {P₀ : (↥(L.grow (j+1)).leaf → Word B m) → ℝ} {K : Rules B m} {i : ι}

def Target (L : Experiment.Layout m) (Λ : Finset Site)
    (H : Word B m → Law B) (K : Rules B m) (p : PricesAt B m Z) (hz : Z ⊆ L.leaf)
    {j k : ℕ} (hk : j < k) {P : (↥(L.grow (j+1)).leaf → Word B m) → ℝ}
    (hp : ∀ x, 0 < P x) (χ : ℝ)
    (D : Finset ↥Z) (A : Finset ((region L Λ).grow (k+1)).Index) (δ : ℝ) :=
  Comparison (L := L.grow (j+1)) H P (fun z => mixed H K j z.val) hp p
    (k := j) (fun z h => (L.priced j z).mpr (hz h)) D
    (chosen (L := region (L.grow (j+1)) Λ) (bridge L Λ hk) A) (δ/8) χ

theorem matched [l.NeBot]
    (h : Converges ν ρ.kernel l (L.grow (j+1)) W
      (fun i => shortRows L (W i) j (depth i) (rows i) ρ.kernel) P₀
      (fun z => mixed ρ.kernel K j z.val))
    (t : Balance.Track B ρ J b G) {hk : j < depth i} {hp : ∀ x, 0 < P₀ x}
    {hz : Z ⊆ L.leaf} {A : Finset ((region L (W i)).grow (depth i+1)).Index}
    (ht : Target L (W i) ρ.kernel K p hz hk hp χ D A δ) :
    Match ν t l L W depth rows p j χ i D A δ :=
  ⟨hk,h.transfer t hp ht⟩

variable {T : Type} {R τ : ℝ} {d N r₀ V m₁ : ℕ}
    {M : Layout T} {s : List (History.Stage (Word B m × U))}
    {G₁ : Shield.Lattice.Mesh T R m₁} {π₀ : ScaleMap G₁ τ r₀}
    {q : T → Spot ((region L (W i)).grow (depth i + 1)) s.length}
    {g : Room q G₁ π₀ M} {E : Epoch _ q M N (depth i) d}
    {hz : ∀ z ∈ Z, (depth i + 1,z) ∈ ((region L (W i)).grow (depth i + 1)).nodes}

theorem ready [l.NeBot]
    (h : Converges ν ρ.kernel l (L.grow (j+1)) W
      (fun i => shortRows L (W i) j (depth i) (rows i) ρ.kernel) P₀
      (fun z => mixed ρ.kernel K j z.val))
    (hr : Available hν t l L W depth rows p j a c ε χ i)
    (hl : L.Separate) (hk : depth i ≤ N) (hu : Unpriced ρ (rows i) (depth i))
    (hf : ∀ I : Finset T, (I.filter fun v => M.level v < M.pivot).card ≤ V)
    (hc : 0 < c) (he : 0 < ε) (hχ : χ ≤ 1)
    (hv : 2*V ≤ a) (hp : (3:ℝ)^Z.card ≤ c * exp a) (hj : 2*M.width*a+d ≤ j)
    {ht : j < depth i} {h₀ : ∀ x, 0 < P₀ x} {hZ : Z ⊆ L.leaf}
    (hc' : Certificate g E hz a c ε (Target L (W i) ρ.kernel K p hZ ht h₀ χ)) :
    Tables hν t (rows i) p g E hz c ε χ := by
  refine hr.tables hl hk hu hf hc he hχ hv hp hj ?_
  intro I δ hi ha F
  exact ⟨fun hs => matched h t ((hc' hi ha).1 hs),
    fun hs => matched h t ((hc' hi ha).2 hs)⟩

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
