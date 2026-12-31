module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Batch

/-! All rows below a stopped vector retain their original unweighted
law when only rows after the stop are corrected. This permits the
same unweighted letter table for a singleton and its entire batch. -/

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

theorem unchanged (h : Closed P) (ha : A ⊆ P) (hs : Disjoint P S)
    (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (r : Experiment.Rows L B) (p : PricesAt B m Z) (k : ℕ)
    (f : (↥A → B) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (law t A ((restore r S ρ.kernel).restart t p k hν).base).mean f =
      (law t A ((restore r ∅ ρ.kernel).restart t p k hν).base).mean f := by
  let K := (restore r S ρ.kernel).book t
  let K₀ := (restore r ∅ ρ.kernel).book t
  let g := fun x : Pattern 2 L.region × L.State B U => f (stopped A b x.2)
  have hg : Bounded g :=
    ⟨(measurable_of_finite (f ∘ stopped A b)).comp measurable_snd,
      fun _ => (hf _).1,fun _ => (hf _).2⟩
  refine (law_mean t A ((restore r S ρ.kernel).restart t p k hν).base f).symm.trans
    (Eq.trans ?_ (law_mean t A ((restore r ∅ ρ.kernel).restart t p k hν).base f))
  change (∫ x, g x ∂Raw.trial ν K.law) = (∫ x, g x ∂Raw.trial ν K₀.law)
  rw [(Raw.sample hν ((restore r S ρ.kernel).rows t)).1.mean g hg,
    (Raw.sample hν ((restore r ∅ ρ.kernel).rows t)).1.mean g hg]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  refine Ordered.local_change (K := K) (J := K₀) rfl h.book h.book
    (b := read L.region σ) (y := read L.region σ) ?_
    (f := f ∘ stopped A b) (fun x y he => congrArg f (funext fun i => common (he _ (ha i.property))))
  rintro (i|⟨⟨_|j,z⟩,hz⟩) hi
  · rfl
  · rfl
  funext x
  change History.retarget t ((restore r S ρ.kernel).rule j z) (L.word b j x z) =
    History.retarget t ((restore r ∅ ρ.kernel).rule j z) (L.word b j x z)
  simp only [restore,dite_eq_left hz,ite_eq_right (disjoint_left.mp hs hi),notMem_empty,ite_false]

theorem estimate.restore_after (h : estimate hν t r (restore r ∅ ρ.kernel) p k D A δ χ)
    (hp : Closed P) (ha : A ⊆ P) (hs : Disjoint P S) :
    estimate hν t r (restore r S ρ.kernel) p k D A δ χ := by
  intro f hf
  rw [unchanged hp ha hs hν t r p k f hf]
  exact h f hf

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
