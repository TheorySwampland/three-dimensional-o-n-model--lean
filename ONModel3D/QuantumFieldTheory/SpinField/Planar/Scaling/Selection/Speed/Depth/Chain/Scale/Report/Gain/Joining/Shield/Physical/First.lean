module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Calibrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Transfer

/-! Price a single upper raw probe against the original base
channel. The first term is the cost tested on the uncorrected
history. The other two terms account for the retained tilt and
the finite change of the private rows. -/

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

open Raw (Evidence Probe)

variable {X : Type} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]

theorem Small.distance (h : Small ρ r S C) (hc : 0 ≤ C) (hν : IsFreeBoundaryState betaChi ν)
    (p : PricesAt B m Z) (t : Balance.Track B ρ J b G) (k : ℕ) (f : L.State B U → X) :
    ∑ x, |atom ((restore r ∅ ρ.kernel).restart t p k hν).base f x -
          atom ((restore r S ρ.kernel).restart t p k hν).base f x| ≤
      2*(exp (C*S.card)-1) := by
  have hp (z : Experiment.Rows L B) : IsProbabilityMeasure (Raw.Weight.law (Λ := L.region)
      (W := L.State B U) (z.restart t p k hν).base) := (z.restart t p k hν).base_prob
  have : IsProbabilityMeasure (Raw.Weight.law (Λ := L.region) (W := L.State B U)
      ((restore r ∅ ρ.kernel).restart t p k hν).base) := hp _
  have : IsProbabilityMeasure (Raw.Weight.law (Λ := L.region) (W := L.State B U)
      ((restore r S ρ.kernel).restart t p k hν).base) := hp _
  refine deviation_cost (Λ := L.region) (W := L.State B U) (Real.one_le_exp_iff.mpr (mul_nonneg hc (Nat.cast_nonneg _)))
    (fun _ hf => ?_) _
  refine deviation (Raw.sample hν ((restore r ∅ ρ.kernel).rows t)).1
    (Raw.sample hν ((restore r S ρ.kernel).rows t)).1 ?_ hf
  intro i η x
  have he := h.row hc t i η x
  by_cases hi : i ∈ S
  · simpa only [ite_eq_left hi] using he
  simpa only [ite_eq_right hi] using he

variable {Y V : Type} [Fintype Y] [Fintype V] [MeasurableSpace Y] [MeasurableSpace V]
    [MeasurableSingletonClass Y] [MeasurableSingletonClass V]
    {H : L.State B U → X} {W : L.State B U → Y} {F : L.State B U → V}
    {R : Probe L.region (L.State B U)} {c : ℝ}

theorem first (h : Small ρ r S C) (hc : 0 ≤ C) (hx : 0 ≤ χ)
    (hw : R.ref = (r.restart t p k hν).weight)
    (hk : R.known = Evidence.record H) (he : R.extra = Evidence.record W)
    (hu : ∀ x y : Pattern 2 L.region × L.State B U, F x.2 = F y.2 → R.read.view x = R.read.view y)
    (ha : Comparison (r.restart t p k hν).base (p.tilt L b k)
      (Raw.trial ν ((restore r S ρ.kernel).book t).law)
      ((fun x => ((H x,W x),F x)) ∘ Prod.snd) ((fun x => ((H x,W x),F x)) ∘ Prod.snd) χ)
    (ht : Trace.cost univ (atom ((restore r ∅ ρ.kernel).restart t p k hν).base
      (fun x => ((H x,W x),F x))) Prod.fst Prod.snd Prod.fst ≤ c) :
    2*(∫ x, R.first x ∂R.ref.law) ≤ c + 4*(2*(exp (C*S.card)-1)) + 4*(2*ha.error) := by
  have hm : MeasurableSingletonClass (L.State B U) :=
    inferInstanceAs (MeasurableSingletonClass ((i : L.Index) → L.letter B U i))
  refine @probe L.region (L.State B U) _ _ hm (r.restart t p k hν).base
    ((restore r S ρ.kernel).restart t p k hν).base (r.restart t p k hν).base_prob
    ((restore r S ρ.kernel).restart t p k hν).base_prob _ _ _ (p.tilt L b k)
    X Y V _ _ _ _ _ _ _ _ _ R H W F _ ha hx hw hk he hu ?_
  let f := fun x => ((H x,W x),F x)
  have hv := h.distance hc hν p t k f
  have h₀ (x) : 0 ≤ atom ((restore r ∅ ρ.kernel).restart t p k hν).base f x :=
    measureReal_nonneg
  have h₁ (x) : 0 ≤ atom ((restore r S ρ.kernel).restart t p k hν).base f x :=
    measureReal_nonneg
  refine (cost_change (fun x _ => h₁ x) (fun x _ => h₀ x)
    Prod.fst Prod.snd Prod.fst).trans (add_le_add ht (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  exact (sum_congr rfl (fun _ _ => abs_sub_comm _ _)).trans_le hv

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
