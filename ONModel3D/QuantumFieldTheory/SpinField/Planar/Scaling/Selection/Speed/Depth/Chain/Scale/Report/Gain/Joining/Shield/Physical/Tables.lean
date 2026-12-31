module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Agreement

/-! Specify only stopped-letter estimates, with the entirely
uncorrected reference in both cases. The single-site inputs are
required above the pivot, including those crossing the price layer. -/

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

attribute [local instance] initialProbability priceProbability

open Layer (Sensor Spot Room Issue ScaleMap)
open Layer.Issue (source)
open Shield.Lattice (point size)

variable {T : Type} {R c ε θ τ : ℝ} {d ℓ K N r₀ : ℕ}
    {M : Layout T} {s : List (History.Stage (Word B m × U))}
    {q : T → Spot L s.length} {σ : Sensor L}
    {H : Shield.Lattice.Mesh T R K} {π₀ : ScaleMap H τ r₀}
    {g : Room q H π₀ M} {E : Epoch L q M N k d}
    {hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes}
    {w : T → Raw.Weight L.region (L.State B U)}

structure Tables (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (r : Experiment.Rows L B) (p : PricesAt B m Z)
    (g : Room q H π₀ M) (E : Epoch L q M N k d)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (c ε χ : ℝ) : Prop where
  upper : ∀ {j S}, Batch M j S → ∀ I : Finset T, I ⊆ S →
    (∀ i ∈ I, M.level i + d < M.pivot) → (∀ i ∈ I, M.level i ≤ M.last) →
    S.card ≤ 2*I.card → S.Nonempty → ∀ ha : (I : Set T).Pairwise M.apart,
      estimate hν t r (restore r ∅ ρ.kernel) p k ∅
        ((frames g E).slice I ha).bottom (c*exp S.card) χ
  lower : ∀ {j S}, Batch M j S → ∀ I : Finset T, I ⊆ S →
    (∀ i ∈ I, M.pivot ≤ M.level i + d) → (∀ i ∈ I, M.level i ≤ M.last) →
    S.card ≤ 2*I.card → S.Nonempty → ∀ ha : (I : Set T).Pairwise M.apart,
      let F := (frames g E).slice I ha
      estimate hν t r (restore r ∅ ρ.kernel) p k (F.removed (shadows hz)) F.bottom (c*exp S.card) χ
  shallow : ∀ i, M.level i + d < M.pivot → M.level i ≤ M.last →
    ∀ ha : (({i} : Finset T) : Set T).Pairwise M.apart,
      estimate hν t r (restore r ∅ ρ.kernel) p k ∅
        ((frames g E).slice {i} ha).bottom (ε/32) χ
  crossing : ∀ i, M.pivot ≤ M.level i + d → M.level i < M.pivot → M.level i ≤ M.last →
    ∀ ha : (({i} : Finset T) : Set T).Pairwise M.apart,
      let F := (frames g E).slice {i} ha
      estimate hν t r (restore r ∅ ρ.kernel) p k (F.removed (shadows hz)) F.bottom (ε/32) χ

omit [Fintype B] [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem earlier_bottom {I : Finset T} (ha : (I : Set T).Pairwise M.apart)
    (hd : ∀ i ∈ I, M.pivot ≤ M.level i + d) :
    ((frames g E).slice I ha).bottom ⊆ earlier L k := by
  intro x hx
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  have hh := (mem_filter.mp hx).2
  change L.level x = L.level (source (q i).home) - d at hh
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have ht := E.top i
  have hp := E.pivot
  have hl := E.rank i
  have hd' := hd i hi
  omega

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
