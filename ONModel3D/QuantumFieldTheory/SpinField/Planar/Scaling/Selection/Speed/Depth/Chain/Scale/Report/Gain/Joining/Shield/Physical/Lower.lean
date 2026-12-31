module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Upper

/-! Charge only the price cells meeting the selected tasks. At a
singleton require a variation estimate only if its first measured
generation is still above the tilt. -/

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

variable {T Y : Type} [MeasurableSpace Y] {I : Finset T} {F : Slice L I}
    {M : Layout T} {r₀ n : ℕ} {u : Region M L.Index r₀} {f : T → L.State B U → Y}
    {c ε : ℝ}

namespace Frames

variable {d : ℕ} (A₀ : Frames L u k d) (G₀ : Shadows L k Z)

theorem lower_group
    (hfit : u.Fits (read L.region) (r.book t))
    (hr : ∀ i, M.level i ≤ M.last → reads b (u.marks i) (A₀.cut i) (f i))
    (hw : ∀ z : ↥Z, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (ho : overlap (u := u) (d := d) G₀ n) (ht : C ≤ allowance n (ε/2))
    (he : ∀ {j S}, Batch M j S → ∀ I : Finset T, I ⊆ S →
      (∀ i ∈ I, M.pivot ≤ M.level i + d) → (∀ i ∈ I, M.level i ≤ M.last) →
      S.card ≤ 2*I.card → S.Nonempty → ∀ ha : (I : Set T).Pairwise M.apart,
      estimate hν t r r p k ((A₀.slice I ha).removed G₀)
        (A₀.slice I ha).bottom (c*exp S.card) χ)
    (hi : ∀ i, M.pivot ≤ M.level i + d → M.level i < M.pivot → M.level i ≤ M.last →
      ∀ ha : (({i} : Finset T) : Set T).Pairwise M.apart,
      estimate hν t r r p k ((A₀.slice {i} ha).removed G₀) (A₀.slice {i} ha).bottom (ε/2) χ) :
    @Copies T L.Index Y (L.letter B U) M r₀ L.region _ _ _ _ _ _ _ u ν
      (r.restart t p k hν).base (r.restart t p k hν).base_prob (p.tilt L b k)
      f (loss c) χ ε (fun i => M.pivot ≤ M.level i + d) := by
  intro j S hs I hj hp hl hh hn
  have ha : (I : Set T).Pairwise M.apart := hs.split.mono hj
  let F := A₀.slice I ha
  have hε' := div_nonneg hε zero_le_two
  have hM := (A₀.count G₀ ha ho hp hl).trans (Nat.mul_le_mul_left n (card_le_card hj))
  have hu := price_bound hc (card_pos.mpr hn) hM hC (allowance_unit hε' hC ht).1
    (le_refl (c*exp S.card))
  refine ⟨Physical.lower (F := F) G₀ hfit (fun i h => hr i (hl i h)) hw hC
    (mul_nonneg hc (Real.exp_pos _).le) (he hs I hj hp hl hh hn ha) hu ?_⟩
  intro i h h'
  have hs' : (({i} : Finset T) : Set T).Pairwise M.apart :=
    ha.mono (show (({i} : Finset T) : Set T) ⊆ (I : Set T) from
      (singleton_subset_iff.mpr h : ({i} : Finset T) ⊆ I))
  refine ⟨ε/2,hε',hi i (hp i h) h' (hl i h) hs',?_⟩
  exact (add_le_add (single_price hε' hC ht (A₀.one G₀ ha ho h (hp i h) (hl i h))) le_rfl).trans_eq
    (add_halves ε)

end Frames

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
