module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Request
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Shallow

/-! For a fixed price layer the unrestricted table criterion follows
from stopped tests at a bounded set of levels. A large lower list
is compared by the price ratio, even if its sensor depth diverges. -/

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


namespace Cut


def Tests (ν : ProbabilityMeasure (SpinConfiguration 2))
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B) (p : PricesAt B m Z)
    (g : Room q H π₀ M) (E : Epoch L q M N k d) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (a : ℕ) (c ε χ : ℝ) :=
  ∀ {I δ}, Request M a c ε I δ → ∀ ha : (I : Set T).Pairwise M.apart,
    let F := (frames g E).slice I ha
    ∀ f : (↥F.bottom → B) → ℝ, (∀ x, f x ∈ Set.Icc 0 1) →
      ((∀ i ∈ I, M.level i + d < M.pivot) →
        |upperMean ν t r p hz F.bottom f - freeMean ν ρ.kernel r F.bottom f| ≤
          δ * (freeMean ν ρ.kernel r F.bottom f)^χ) ∧
      ((∀ i ∈ I, M.pivot ≤ M.level i + d) →
        |lowerMean ν ρ.kernel r p hz F f - freeMean ν ρ.kernel r F.bottom f| ≤
          δ * (freeMean ν ρ.kernel r F.bottom f)^χ)

theorem Tests.tables {a V : ℕ} (h : Tests ν t r p g E hz a c ε χ)
    (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate) (hu : Unpriced ρ r k)
    (hf : ∀ I : Finset T, (I.filter fun i => M.level i < M.pivot).card ≤ V)
    (hc : 0 ≤ c) (hχ : χ ≤ 1) (hv : 2*V ≤ a) (hp : (3:ℝ)^Z.card ≤ c * exp a) :
    Tables hν t r p g E hz c ε χ := by
  constructor
  · intro j S hS I hI hd ht hm hn ha
    have he : S.card ≤ a := by
      have hi : I.card ≤ V := by
        have hh := hf I
        rwa [filter_true_of_mem (s := I) (p := fun i => M.level i < M.pivot)
          (fun i hi => (Nat.le_add_right _ d).trans_lt (hd i hi))] at hh
      exact hm.trans ((Nat.mul_le_mul_left _ hi).trans hv)
    refine shallow (F := (frames g E).slice I ha) hl hz
      (fun i h => (frames g E).upper i (hd i h)) ?_
    exact fun f h' => (h (.batch hS hI ht hm hn he) ha f h').1 hd
  · intro j S hS I hI hd ht hm hn ha
    by_cases he : S.card ≤ a
    · exact deep (F := (frames g E).slice I ha) hl (hz := hz)
        fun f h' => (h (.batch hS hI ht hm hn he) ha f h').2 hd
    exact large hu (earlier_bottom ha hd)
      (hp.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (Nat.cast_le.mpr (le_of_not_ge he))) hc)) hχ
  · intro i hd ht ha
    have hi : Request M a c ε {i} (ε/32) := .single ((Nat.le_add_right _ d).trans_lt hd) ht
    have hp' : ∀ j ∈ ({i} : Finset T), M.level j + d < M.pivot :=
      fun j hj => by rwa [mem_singleton.mp hj]
    exact shallow (F := (frames g E).slice {i} ha) hl hz
      (fun j hj => (frames g E).upper j (hp' j hj))
      (fun f h' => (h hi ha f h').1 hp')
  · intro i hd hi ht ha
    exact deep (F := (frames g E).slice {i} ha) hl (hz := hz)
      fun f h' => (h (.single hi ht) ha f h').2 (fun j hj => by rwa [mem_singleton.mp hj])

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
