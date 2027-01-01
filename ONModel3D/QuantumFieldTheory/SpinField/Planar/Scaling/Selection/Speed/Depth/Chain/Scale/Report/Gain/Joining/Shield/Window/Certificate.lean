module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Band

/-! The analytic comparison is required on a bounded set of levels.
Every test may use its own function of the stopped letters. The
transfer premise also specifies the correct set of omitted prices. -/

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

attribute [local instance 2000] stopDecidable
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


namespace Window


variable {a : ℕ} {P₀ : Finset ↥Z → Finset L.Index → ℝ → Prop}

def Certificate (g : Room q H π₀ M) (E : Epoch L q M N k d)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (a : ℕ) (c ε : ℝ)
    (P₀ : Finset ↥Z → Finset L.Index → ℝ → Prop) :=
  ∀ {I δ}, Cut.Request M a c ε I δ → ∀ ha : (I : Set T).Pairwise M.apart,
    let F := (frames g E).slice I ha
    ((∀ i ∈ I, M.level i + d < M.pivot) → P₀ ∅ F.bottom δ) ∧
      ((∀ i ∈ I, M.pivot ≤ M.level i + d) → P₀ (F.removed (shadows hz)) F.bottom δ)

theorem Certificate.tests (h : Certificate g E hz a c ε P₀)
    (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate) (hk : k ≤ N)
    (hc : 0 < c) (he : 0 < ε) (hr : ∀ {I δ}, Cut.Request M a c ε I δ →
      ∀ D A, (∀ x ∈ A, k+1 ≤ L.level x + (2*M.width*a+d)) → 0 < δ →
        P₀ D A δ → estimate hν t r (restore r ∅ ρ.kernel) p k D A δ χ) :
    Cut.Tests ν t r p g E hz a c ε χ := by
  intro I δ hi ha F f hf
  have hm := hr hi
  have hd : ∀ x ∈ F.bottom, k+1 ≤ L.level x + (2*M.width*a+d) :=
    fun _ hx => hi.level (E := E) (g := g) (ha := ha) hk hx
  have hh : Cut.freeMean ν ρ.kernel r F.bottom f =
      (law t F.bottom ((restore r ∅ ρ.kernel).restart t p k hν).base).mean f :=
    Cut.reference_mean hν hl t _ p k F f
  constructor
  · intro hp
    have hb : ∀ x ∈ F.bottom, k+1 ≤ L.level x := by
      intro x hx
      obtain ⟨i,hj,hx⟩ := mem_biUnion.mp hx
      exact ((frames g E).upper i (hp i hj)).trans_eq (mem_filter.mp hx).2.symm
    rw [hh,← Cut.upper_exact hν hl t r p hz hb]
    exact hm _ _ hd (hi.cost hc he) ((h hi ha).1 hp) f hf
  intro hp
  rw [hh,← Cut.lower_exact hν hl t r p hz F]
  exact hm _ _ hd (hi.cost hc he) ((h hi ha).2 hp) f hf

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
