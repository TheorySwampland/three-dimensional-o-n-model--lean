module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Batch

/-! Use the same upper replica for the batch and every one of its
singleton prices. The lower replica always uses the original rows,
and only boxes that start above the tilt require a singleton bound. -/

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

def upper (hfit : u.Fits (read L.region) (r.book t)) (hm : ∀ i, Closed (u.marks i))
    (hh : ∀ i ∈ I, k+1 ≤ F.cut i) (hl : ∀ i ∈ I, M.level i < M.pivot)
    (hr : ∀ i ∈ I, reads b (F.marks i) (F.cut i) (f i))
    (hw : ∀ z : ↥Z, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (he : estimate hν t r (restore r F.after ρ.kernel) p k ∅ F.bottom δ χ)
    (ht : 1+δ ≤ exp (c*n))
    (hε : 0 ≤ ε)
    (hi : ∀ i, ∀ h : i ∈ I, estimate hν t r (restore r F.after ρ.kernel) p k ∅
      (F.one i h).bottom ε χ) :
    @Replica T L.Index Y (L.letter B U) M r₀ L.region _ _ _ _ _ _ _ u ν
      (r.restart t p k hν).base (r.restart t p k hν).base_prob (p.tilt L b k) f I n c χ ε := by
  refine batch (restore_fits hfit hm _) (shared_restore _)
    (fun i h h' => (not_lt.mpr h' (hl i h)).elim) hw hc hr (F.all_kept Z hh) hd he ?_ ?_
  · simpa only [card_empty,Nat.cast_zero,mul_zero,Real.exp_zero,one_mul] using ht
  intro i h _
  refine ⟨∅,ε,⟨(F.one i h).all_kept Z ?_⟩,hε,hi i h,?_⟩
  · intro j hj
    exact hh j ((singleton_subset_iff.mpr h) hj)
  simp

def lower (G : Shadows L k Z)
    (hfit : u.Fits (read L.region) (r.book t))
    (hr : ∀ i ∈ I, reads b (F.marks i) (F.cut i) (f i))
    (hw : ∀ z : ↥Z, ∀ y, p.factor z y ∈ Set.Icc (exp (-C)) (exp C))
    (hc : 0 ≤ C) (hd : 0 ≤ δ)
    (he : estimate hν t r r p k (F.removed G) F.bottom δ χ)
    (ht : exp (C*(F.removed G).card) * (1+δ) ≤ exp (c*n))
    (hi : ∀ i, ∀ h : i ∈ I, M.level i < M.pivot → ∃ e : ℝ, 0 ≤ e ∧
      estimate hν t r r p k ((F.one i h).removed G) (F.one i h).bottom e χ ∧
      exp (C*((F.one i h).removed G).card) - 1 + e ≤ ε) :
    @Replica T L.Index Y (L.letter B U) M r₀ L.region _ _ _ _ _ _ _ u ν
      (r.restart t p k hν).base (r.restart t p k hν).base_prob (p.tilt L b k) f I n c χ ε := by
  refine batch hfit (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) hw hc hr (F.rest G) hd he ht ?_
  intro i h hl
  obtain ⟨e,he,ht⟩ := hi i h hl
  exact ⟨_,e,⟨(F.one i h).rest G⟩,he,ht⟩

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
