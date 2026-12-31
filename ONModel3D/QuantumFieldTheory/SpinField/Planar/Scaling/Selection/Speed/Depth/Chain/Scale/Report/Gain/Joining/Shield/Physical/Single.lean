module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Criterion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Prove the one-box input at every task above the pivot. The same
allowance pays the deleted prices and the finite change back to the
original private kernel, without enlarging the rate for deeper tasks. -/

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

theorem Tables.first (h : Tables hν t r p g E hz c ε χ)
    (hm : 0 < m) (hx : g.cell = point L ℓ N)
    (hs : ∀ i, H.side i = size m ℓ N (L.level (source (q i).home)))
    (hl : L.Separate)
    (hw : ∀ z : ↥Z, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hC : 0 ≤ C) (hχ : 0 ≤ χ) (hε : 0 ≤ ε)
    (ht : C ≤ allowance (2*slots m d R) (ε/32))
    (hr : Small ρ r univ C)
    {i : T} (hi : M.level i < M.pivot) (hj : M.level i ≤ M.last)
    (hb : baseline hν t r p k σ s (q i) ≤ ε)
    (ha : (({i} : Finset T) : Set T).Pairwise M.apart) :
    (∫ x, ((q i).probe σ b s (r.restart t p k hν).weight).first x
      ∂(r.restart t p k hν).weight.law) ≤ ε := by
  let F := (frames g E).slice {i} ha
  have hu : F.after.card ≤ 2 * slots m d R := (later_count g E hm hx hs ha).trans (by omega)
  have hv := single_price (by positivity : 0 ≤ ε/32) hC ht hu
  have hu' : Small ρ r F.after C :=
    fun j z hj _ => hr j z hj (mem_univ _)
  have ho : ∃ D : Finset ↥Z, Nonempty (Protected F k D) ∧ D.card ≤ 2*slots m d R ∧
      estimate hν t r (restore r ∅ ρ.kernel) p k D F.bottom (ε/32) χ := by
    by_cases hp : M.level i + d < M.pivot
    · refine ⟨∅,⟨F.all_kept Z ?_⟩,by simp,h.shallow i hp hj ha⟩
      intro j hj
      rw [mem_singleton.mp hj]
      exact (frames g E).upper i hp
    have he := not_lt.mp hp
    have hh := overlap g (h := E) hm hx hs hl hz
    refine ⟨F.removed (shadows hz),⟨F.rest _⟩,?_,h.crossing i he hi hj ha⟩
    have hd := (frames g E).count (shadows hz) ha hh
      (fun j hj => by rw [mem_singleton.mp hj]; exact he)
      (fun j hy => by rw [mem_singleton.mp hy]; exact hj)
    simpa only [card_singleton,mul_one] using hd
  obtain ⟨D,⟨H⟩,hd,he⟩ := ho
  have hy := single_price (by positivity : 0 ≤ ε/32) hC ht hd
  exact test (F := F) (mem_singleton_self i) (E.above i hj) rfl H hu' hC
    (fun z _ => hw z) hC hχ (by positivity) (he.restore_after F.prior F.included F.apart)
    hb (by linarith only [hε,hv,hy])

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
