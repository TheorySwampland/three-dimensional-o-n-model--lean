module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Outside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Frames
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Two

/-! A shallow report ends strictly above every price input.
Consequently its stopped law can be compared to the wholly
uncorrected law before restoring the common private rows. -/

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

theorem upper_group
    (hfit : u.Fits (read L.region) (r.book t))
    (hr : ∀ i, M.level i ≤ M.last → reads b (u.marks i) (A₀.cut i) (f i))
    (hw : ∀ z : ↥Z, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hC : 0 ≤ C) (hc : 0 ≤ c) (hε : 0 ≤ ε)
    (he : ∀ {j S}, Batch M j S → ∀ I : Finset T, I ⊆ S →
      (∀ i ∈ I, M.level i + d < M.pivot) → (∀ i ∈ I, M.level i ≤ M.last) →
      S.card ≤ 2*I.card → S.Nonempty → ∀ ha : (I : Set T).Pairwise M.apart,
      estimate hν t r (restore r ∅ ρ.kernel) p k ∅ (A₀.slice I ha).bottom (c*exp S.card) χ)
    (hi : ∀ i, M.level i + d < M.pivot → M.level i ≤ M.last →
      ∀ ha : (({i} : Finset T) : Set T).Pairwise M.apart,
      estimate hν t r (restore r ∅ ρ.kernel) p k ∅ (A₀.slice {i} ha).bottom ε χ) :
    @Copies T L.Index Y (L.letter B U) M r₀ L.region _ _ _ _ _ _ _ u ν
      (r.restart t p k hν).base (r.restart t p k hν).base_prob (p.tilt L b k)
      f (loss c) χ ε (fun i => M.level i + d < M.pivot) := by
  intro j S hs I hj hp hl hh hn
  have ha : (I : Set T).Pairwise M.apart := hs.split.mono hj
  let F := A₀.slice I ha
  have hu : 1 + c * exp S.card ≤ exp (loss c * S.card) := by
    simpa only [Nat.cast_zero,mul_zero,Real.exp_zero,one_mul] using
      price_bound (d := 0) (C := 0) (M := 0) hc (card_pos.mpr hn) (Nat.zero_le _)
        le_rfl (by simp) (le_refl (c*exp S.card))
  refine ⟨Physical.upper (F := F) hfit A₀.closed (fun i h => A₀.upper i (hp i h))
    (fun i h => (Nat.le_add_right _ d).trans_lt (hp i h))
    (fun i h => hr i (hl i h)) hw hC (mul_nonneg hc (Real.exp_pos _).le)
    ((he hs I hj hp hl hh hn ha).restore_after F.prior F.included F.apart) hu hε ?_⟩
  intro i h
  have hs' : (({i} : Finset T) : Set T).Pairwise M.apart :=
    ha.mono (show (({i} : Finset T) : Set T) ⊆ (I : Set T) from
      (singleton_subset_iff.mpr h : ({i} : Finset T) ⊆ I))
  exact (hi i (hp i h) (hl i h) hs').restore_after F.prior
    (A₀.singleton_in ha h) F.apart

end Frames

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
