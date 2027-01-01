module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Height

/-! The two stationary comparisons suffice for the finite-table
certificate. The upper test uses the original word law. The lower
test sees the magnetic field with exactly the erased prices. -/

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

open Physical.Window (region bridge chosen Certificate)
open Layer (Spot Room ScaleMap)
open Critical
open Experiment.Reading (regroup)

variable {Λ : Finset Site} {hZ : Z ⊆ L.leaf}
    {T : Type} {j a N d r₀ m₁ : ℕ} {R τ c ε κ : ℝ}
    {M : Layout T} {s : List (History.Stage (Word B m × U))}
    {G₁ : Shield.Lattice.Mesh T R m₁} {π₀ : ScaleMap G₁ τ r₀}
    {q : T → Spot ((region L Λ).grow (k + 1)) s.length}
    {g : Room q G₁ π₀ M} {E : Epoch _ q M N k d}
    {hz : ∀ z ∈ Z, (k+1,z) ∈ ((region L Λ).grow (k+1)).nodes}
    {P₁ : Reference.Sensor (Field 2) B} {μ : ProbabilityMeasure (Field 2)}
    {K : Rules B m} {P₀ : (↥L.leaf → Word B m) → ℝ}
    {K₀ : ↥L.nodes → Word B m → Law B}

local notation "L₁" => Experiment.Layout.grow L (j+1)


def Tests (g : Room q G₁ π₀ M) (E : Epoch _ q M N k d)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ ((region L Λ).grow (k+1)).nodes)
    (a : ℕ) (c ε χ : ℝ) (p : PricesAt B m Z) (hZ : Z ⊆ L.leaf)
    (P₁ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (H : Word B m → Law B) (P₀ : (↥L.leaf → Word B m) → ℝ)
    (K₀ : ↥L.nodes → Word B m → Law B) (ht : j < k) :=
  ∀ {I δ}, Cut.Request M a c ε I δ → ∀ ha : (I : Set T).Pairwise M.apart,
    let F := (frames g E).slice I ha
    let A := chosen (bridge L Λ ht) F.bottom
    ((∀ i ∈ I, M.level i + d < M.pivot) →
      Upper H P₀ K₀ p hZ (chosen (L.embedding j) A) (δ/8) χ) ∧
    ((∀ i ∈ I, M.pivot ≤ M.level i + d) →
      Lower (L := L₁) P₁ μ H p (k := j) (fun z h => (L.priced j z).mpr (hZ h))
        (F.removed (shadows hz)) A (δ/8) χ)

theorem certificate (t : Balance.Track B ρ J b G) (hl : L.Separate) (hk : k ≤ N)
    (hκ : 0 < κ) (hu : κ ≤ 1) (hp : ∀ w y, κ ≤ (ρ.kernel w).mass y)
    (hm : Marginal L j ρ.kernel (entries ((regroup P₁ m).draw μ) (L₁).leaf)
      (fun z => mixed ρ.kernel K j z.val) P₀ K₀)
    {ht : j < k}
    (hc : Tests g E hz a c ε χ p hZ P₁ μ ρ.kernel P₀ K₀ ht) :
    Certificate g E hz a c ε (Target L Λ ρ.kernel K p hZ ht
      (sensor_pos (regroup P₁ m) μ (L₁).leaf) χ) := by
  have hl' := L.grow_separate hl (j+1)
  have hr := (region L Λ).grow_separate (Window.separate L Λ hl) (k+1)
  have he : k-j-1+1+j = k := by omega
  intro I δ hi ha F
  have hd := Window.disjoint (bridge L Λ ht) (F.disjoint_bottom hr)
  constructor
  · intro hs
    exact upper _ hm (fun _ hx => Window.strict (bridge L Λ ht)
      (g := g) (E := E) (ha := ha) he hs hx) ((hc hi ha).1 hs)
  intro hs
  refine lower_compare (t := t) (κ := κ) P₁ μ K p _ hl' (Window.early (bridge L Λ ht)
    (g := g) (E := E) (ha := ha) he hk hs) hd
    (fun _ hv _ hx => Window.outside (bridge L Λ ht) he F _ hz hv hx) ?_ ((hc hi ha).2 hs)
  exact base P₁ μ hl' t (Window.only_nodes (bridge L Λ ht) _) hd hκ hu hp

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
