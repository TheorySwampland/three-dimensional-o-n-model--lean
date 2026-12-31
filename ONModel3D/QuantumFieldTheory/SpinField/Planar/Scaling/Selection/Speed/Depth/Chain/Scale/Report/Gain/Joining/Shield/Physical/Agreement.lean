module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Geometry

/-! Below the tilt, the original private chain still runs. Its
unweighted letter table at any stopped subset of those rows agrees
with that of the entirely uncorrected chain, including pixels. -/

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

def Unpriced (ρ : Tier.Route B (Word B m)) (r : Experiment.Rows L B) (k : ℕ) :=
  ∀ i, i < k → ∀ z, (i+1,z) ∈ L.nodes → r.rule i z = ρ.kernel

theorem Unpriced.mean (h : Unpriced ρ r k) (ha : A ⊆ earlier L k)
    (hν : IsFreeBoundaryState betaChi ν) (t : Balance.Track B ρ J b G)
    (p : PricesAt B m Z) (f : (↥A → B) → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) :
    (law t A (r.restart t p k hν).base).mean f =
      (law t A ((restore r ∅ ρ.kernel).restart t p k hν).base).mean f := by
  let K := r.book t
  let K₀ := (restore r ∅ ρ.kernel).book t
  let g := fun x : Pattern 2 L.region × L.State B U => f (stopped A b x.2)
  have hg : Bounded g :=
    ⟨(measurable_of_finite (f ∘ stopped A b)).comp measurable_snd,
      fun _ => (hf _).1,fun _ => (hf _).2⟩
  refine (law_mean t A (r.restart t p k hν).base f).symm.trans
    (Eq.trans ?_ (law_mean t A ((restore r ∅ ρ.kernel).restart t p k hν).base f))
  change (∫ x, g x ∂Raw.trial ν K.law) = (∫ x, g x ∂Raw.trial ν K₀.law)
  rw [(Raw.sample hν (r.rows t)).1.mean g hg,
    (Raw.sample hν ((restore r ∅ ρ.kernel).rows t)).1.mean g hg]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hp := earlier_closed L k
  refine Ordered.local_change (K := K) (J := K₀) rfl hp.book hp.book
    (b := read L.region σ) (y := read L.region σ) ?_
    (f := f ∘ stopped A b) (fun x y he => congrArg f (funext fun i => common (he _ (ha i.property))))
  rintro (i|⟨⟨_|j,z⟩,hz⟩) hi
  · rfl
  · rfl
  have hl : j+1+1 ≤ k+1 := (mem_filter.mp hi).2
  funext x
  change History.retarget t (r.rule j z) (L.word b j x z) =
    History.retarget t ((restore r ∅ ρ.kernel).rule j z) (L.word b j x z)
  simp only [restore,dite_eq_left hz,notMem_empty,ite_false,h j (by omega) z hz]

theorem estimate.unpriced (h : estimate hν t r (restore r ∅ ρ.kernel) p k D A δ χ)
    (hu : Unpriced ρ r k) (ha : A ⊆ earlier L k) :
    estimate hν t r r p k D A δ χ := by
  intro g hg
  rw [hu.mean ha hν t p g hg]
  exact h g hg

theorem estimate.weaken (h : estimate hν t r r' p k D A δ χ) (hu : δ ≤ ε) :
    estimate hν t r r' p k D A ε χ := by
  intro g hg
  exact (h g hg).trans (mul_le_mul_of_nonneg_right hu
    (Real.rpow_nonneg (Law.mean_nonneg _ (fun i => (hg i).1)) _))

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
