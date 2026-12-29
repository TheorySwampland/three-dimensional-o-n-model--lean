module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sum
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

/-! Counting the exceptional event that admits a separated selection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump

open Finset MeasureTheory
open scoped Classical

variable {X : Type*}

/-- Bad sites in the observed region at a fixed sample. -/
def badSites (I : Finset Site) (bad : Site → Set X) (ω : X) : Finset Site :=
  I.filter (fun i => ω ∈ bad i)

/-- The exceptional event with a separated selection of bad sites. -/
def crowded (I : Finset Site) (R : ℝ) (K : ℕ) (bad : Site → Set X) : Set X :=
  {ω | ∃ P : Finset Site, P ⊆ badSites I bad ω ∧ P.card = K ∧
    (P : Set Site).Pairwise (fun x y => R ≤ dist x y)}

private def selections (I : Finset Site) (R : ℝ) (K : ℕ) : Finset (Finset Site) :=
  (I.powersetCard K).filter (fun P => (P : Set Site).Pairwise (fun x y => R ≤ dist x y))

private theorem crowded_eq (I : Finset Site) (R : ℝ) (K : ℕ) (bad : Site → Set X) :
    crowded I R K bad = ⋃ P ∈ selections I R K, ⋂ i ∈ P, bad i := by
  ext ω
  simp only [crowded, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
  constructor
  · rintro ⟨P, hP, hcard, hsep⟩
    refine ⟨P, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, hcard⟩, hsep⟩, ?_⟩
    · exact hP.trans (filter_subset _ _)
    · exact fun i hi => (mem_filter.mp (hP hi)).2
  · rintro ⟨P, hP, hbad⟩
    obtain ⟨ha, hsep⟩ := mem_filter.mp hP
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp ha
    exact ⟨P, fun i hi => mem_filter.mpr ⟨hsub hi, hbad i hi⟩, hcard, hsep⟩

variable [MeasurableSpace X]

theorem crowded_measurable {I : Finset Site} {R : ℝ} {K : ℕ} {bad : Site → Set X}
    (hbad : ∀ i ∈ I, MeasurableSet (bad i)) : MeasurableSet (crowded I R K bad) := by
  rw [crowded_eq]
  apply Finset.measurableSet_biUnion
  intro P hP
  have hsub := (mem_powersetCard.mp (mem_filter.mp hP).1).1
  exact P.finite_toSet.measurableSet_biInter fun i hi => hbad i (hsub hi)

theorem crowded_bound (μ : Measure X) [IsFiniteMeasure μ] {I : Finset Site}
    {R p : ℝ} {K : ℕ} {bad : Site → Set X} (hp : 0 ≤ p)
    (hjoint : ∀ P : Finset Site, P ⊆ I → P.card = K →
      (P : Set Site).Pairwise (fun x y => R ≤ dist x y) →
      μ.real (⋂ i ∈ P, bad i) ≤ p ^ K) :
    μ.real (crowded I R K bad) ≤ ((I.card : ℝ) * p) ^ K := by
  have hcard : (selections I R K).card ≤ I.card ^ K :=
    (card_filter_le _ _).trans ((card_powersetCard _ _).le.trans (Nat.choose_le_pow _ _))
  rw [crowded_eq, mul_pow, ← Nat.cast_pow]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  calc
    _ ≤ ∑ _P ∈ selections I R K, p ^ K := by
      apply sum_le_sum
      intro P hP
      obtain ⟨ha, hsep⟩ := mem_filter.mp hP
      obtain ⟨hsub, hcard'⟩ := mem_powersetCard.mp ha
      exact hjoint P hsub hcard' hsep
    _ = ((selections I R K).card : ℝ) * p ^ K := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (pow_nonneg hp _)

theorem crowded_volume (μ : Measure X) [IsFiniteMeasure μ] {I : Finset Site}
    {R p A : ℝ} {K : ℕ} {bad : Site → Set X} (hp : 0 ≤ p) (hI : (I.card : ℝ) ≤ A)
    (hjoint : ∀ P : Finset Site, P ⊆ I → P.card = K →
      (P : Set Site).Pairwise (fun x y => R ≤ dist x y) →
      μ.real (⋂ i ∈ P, bad i) ≤ p ^ K) :
    μ.real (crowded I R K bad) ≤ (A * p) ^ K :=
  (crowded_bound μ hp hjoint).trans <| pow_le_pow_left₀
    (mul_nonneg (Nat.cast_nonneg _) hp) (mul_le_mul_of_nonneg_right hI hp) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Clump
end
