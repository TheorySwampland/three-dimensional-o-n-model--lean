module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm
import Mathlib.Logic.Equiv.Set
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! A successor gives a displacement and the outgoing index at the new
site. Each outgoing arrow sends to its successor the value seen there.
Bijectivity on the actual copies makes every value arrive once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm

open Filter MeasureTheory
open scoped ENNReal Classical

variable {Ω I G : Type*} {τ : G → Ω → Ω} {δ : Ω × I → G × I} {A B : I → Set Ω}

/-- All occupied addresses in a sample. -/
def addresses (τ : G → Ω → Ω) (A : I → Set Ω) (ω : Ω) : Set (G × I) :=
  {p | τ p.1 ω ∈ A p.2}

/-- Move to a successor without recentering the ambient sample. -/
def move [Add G] (τ : G → Ω → Ω) (δ : Ω × I → G × I) (ω : Ω) (p : G × I) : G × I :=
  let q := δ (τ p.1 ω,p.2)
  (p.1 + q.1,q.2)

/-- Root the sample at the departure site of the successor. -/
def reroot (τ : G → Ω → Ω) (δ : Ω × I → G × I) (p : Ω × I) : Ω × I :=
  (τ (δ p).1 p.1,(δ p).2)

private def sent (A : I → Set Ω) (δ : Ω × I → G × I) (H : Ω × I → ℝ≥0∞)
    (z : G) (ω : Ω) : ℝ≥0∞ :=
  ∑' i, (A i).indicator (fun u => if (δ (u,i)).1 = z then H (u,i) else 0) ω

private theorem sent_sum (H : Ω × I → ℝ≥0∞) (ω : Ω) :
    (∑' z, sent A δ H z ω) = ∑' i, (A i).indicator (fun u => H (u,i)) ω := by
  unfold sent
  rw [tsum_comm]
  refine tsum_congr fun i => ?_
  by_cases hi : ω ∈ A i
  · simp only [Set.indicator_of_mem hi]
    exact tsum_ite_eq' _ (fun _ => H (ω,i))
  · simp [Set.indicator_of_notMem hi]

private theorem received_sum [AddGroup G] (F : Ω × I → ℝ≥0∞) (ω : Ω)
    (hzero : τ 0 ω = ω) (hinv : ∀ z, τ (-z) (τ z ω) = ω)
    (hb : Set.BijOn (move τ δ ω) (addresses τ A ω) (addresses τ B ω)) :
    (∑' z, sent A δ (F ∘ reroot τ δ) (-z) (τ z ω)) =
      ∑' i, (B i).indicator (fun u => F (u,i)) ω := by
  let D := addresses τ A ω
  let E := addresses τ B ω
  let L := fun p : G × I => if p.1 = 0 then F (ω,p.2) else 0
  calc
    _ = ∑' p : D, L (move τ δ ω p) := by
      rw [tsum_subtype D (fun p => L (move τ δ ω p)),tsum_prod']
      refine tsum_congr fun z => tsum_congr fun i => ?_
      by_cases hi : τ z ω ∈ A i
      · by_cases hd : (δ (τ z ω,i)).1 = -z
        · simp [Set.indicator,D,addresses,hi,L,move,reroot,hd,hinv]
        · have hn : z + (δ (τ z ω,i)).1 ≠ 0 := fun h =>
            hd (add_left_cancel (h.trans (add_neg_cancel z).symm))
          simp [Set.indicator,D,addresses,hi,L,move,hd,hn]
      · simp [Set.indicator,D,addresses,hi]
    _ = ∑' p : E, L p := (hb.equiv _).tsum_eq fun p => L p
    _ = _ := by
      rw [tsum_subtype E L,tsum_prod',tsum_eq_single (0 : G)]
      · exact tsum_congr fun i => by simp [Set.indicator,E,addresses,hzero,L]
      · intro z hz
        simp [Set.indicator,L,hz]

variable [MeasurableSpace Ω] [MeasurableSpace I] [MeasurableSpace G]
    [MeasurableSingletonClass G]

theorem measurable_reroot [Countable G] (hτ : ∀ z, Measurable (τ z)) (hδ : Measurable δ) :
    Measurable (reroot τ δ) := by
  have hm : Measurable (fun p : G × Ω => τ p.1 p.2) := measurable_from_prod_countable_right hτ
  exact (hm.comp (hδ.fst.prodMk measurable_fst)).prodMk hδ.snd

variable [Countable I]

private theorem measurable_sent (hA : ∀ i, MeasurableSet (A i)) (hδ : Measurable δ)
    {H : Ω × I → ℝ≥0∞} (hH : Measurable H) (z : G) : Measurable (sent A δ H z) := by
  unfold sent
  refine Measurable.tsum fun i => Measurable.indicator ?_ (hA i)
  refine Measurable.ite ?_ (hH.comp measurable_prodMk_right) measurable_const
  exact (hδ.fst.comp measurable_prodMk_right) (measurableSet_singleton z)

/-- Reindex roots by a bijection of occupied addresses and recenter at the
new sites. This includes moving from reference endpoints to actual departures. -/
theorem measurePreserving_between [AddGroup G] [Countable G] {μ : Measure Ω}
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hzero : ∀ ω, τ 0 ω = ω) (hinv : ∀ z ω, τ (-z) (τ z ω) = ω)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i)) (hδ : Measurable δ)
    (hb : ∀ᵐ ω ∂μ, Set.BijOn (move τ δ ω) (addresses τ A ω) (addresses τ B ω)) :
    MeasurePreserving (reroot τ δ) (measure μ A) (measure μ B) := by
  have hm := measurable_reroot (fun z => (hτ z).measurable) hδ
  refine ⟨hm,Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF hm]
  let H := F ∘ reroot τ δ
  have hH : Measurable H := hF.comp hm
  calc
    _ = ∫⁻ ω, ∑' i, (A i).indicator (fun u => H (u,i)) ω ∂μ := lintegral_measure hA hH
    _ = ∫⁻ ω, ∑' z, sent A δ H z ω ∂μ :=
      lintegral_congr fun ω => (sent_sum H ω).symm
    _ = ∫⁻ ω, ∑' z, sent A δ H (-z) (τ z ω) ∂μ :=
      mass_transport hτ (measurable_sent hA hδ hH)
    _ = ∫⁻ ω, ∑' i, (B i).indicator (fun u => F (u,i)) ω ∂μ :=
      lintegral_congr_ae (hb.mono fun ω h =>
        received_sum F ω (hzero ω) (fun z => hinv z ω) h)
    _ = _ := (lintegral_measure hB hF).symm

/-- A translation-covariant bijection of occupied addresses preserves the Palm
measure after recentering. No finite mass or ergodicity is needed here. -/
theorem measurePreserving_reroot [AddGroup G] [Countable G] {μ : Measure Ω}
    (hτ : ∀ z, MeasurePreserving (τ z) μ μ)
    (hzero : ∀ ω, τ 0 ω = ω) (hinv : ∀ z ω, τ (-z) (τ z ω) = ω)
    (hA : ∀ i, MeasurableSet (A i)) (hδ : Measurable δ)
    (hb : ∀ᵐ ω ∂μ, Set.BijOn (move τ δ ω) (addresses τ A ω) (addresses τ A ω)) :
    MeasurePreserving (reroot τ δ) (measure μ A) (measure μ A) :=
  measurePreserving_between hτ hzero hinv hA hA hδ hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Palm
end
