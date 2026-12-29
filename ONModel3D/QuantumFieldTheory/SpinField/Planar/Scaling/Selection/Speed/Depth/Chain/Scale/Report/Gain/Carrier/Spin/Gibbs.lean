module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update
import Mathlib.Tactic.Ring

/-! Replace an input by its average over a finite region of spins. The
letters whose cells lie outside the region do not see the change. The
letter at the origin sees it, and this is again a private change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open MeasureTheory Reference Finset StatisticalMechanics NonGaussian
open Critical Stress.Fixed
open Meet.Reading (Hilbert)
open UniqueCFT.Report (Law)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {U : Sensor Ω A} {ν : ProbabilityMeasure Ω} {Λ : Finset Site}
    {X : Ω → ℝ} {V : Ω → A → ℝ} {S : Finset Site}

/-- The letter at this site does not read the region. -/
def Outside (U : Sensor Ω A) (Λ : Finset Site) (i : Site) : Prop :=
  ∀ σ η a, (U.read (fillRegion Λ σ η) i).mass a = (U.read σ i).mass a

theorem prob_bounded (U : Sensor Ω A) (S : Finset Site) (x : ↥S → A) : IsBoundedObservable (prob U S x) :=
  ⟨prob_measurable U S x,1,fun σ => (abs_of_nonneg (prob_nonneg U S x σ)).trans_le (prob_le U S x σ)⟩

/-- A bounded factor which does not read the region sees only the average. -/
theorem average_out (hg : IsGibbsState betaChi ν) (hX : IsBoundedObservable X)
    {Y : Ω → ℝ} (hY : IsBoundedObservable Y) (he : ∀ σ η, Y (fillRegion Λ σ η) = Y σ) :
    ∫ σ, (X σ-gibbsAverage Λ X σ)*Y σ ∂ν.toMeasure = 0 := by
  have h := integral_gibbsAverage_mul hg hX hY he
  have h₁ := (hX.mul hY).integrable ν
  have h₂ := ((hX.gibbsAverage Λ).mul hY).integrable ν
  simp only [sub_mul]
  rw [integral_sub h₁ h₂,← h,sub_self]

private theorem rest_bounded (U : Sensor Ω A) (S : Finset Site) (x : ↥S → A) (T : Finset ↥S) :
    IsBoundedObservable fun σ => ∏ i ∈ T, (U.read σ i.val).mass (x i) := by
  refine ⟨measurable_prod _ fun i _ => U.measurable i.val (x i),1,fun σ => ?_⟩
  rw [abs_of_nonneg (prod_nonneg fun i _ => ((U.read σ i.val).positive (x i)).le)]
  exact prod_le_one₀ (fun i _ => ((U.read σ i.val).positive (x i)).le)
    fun i _ => (U.read σ i.val).le_one _

theorem mark_split (U : Sensor Ω A) (V : Ω → A → ℝ) (x : ↥S → A) (hs : 0 ∈ S) (σ : Ω) :
    mark U V S x 0 σ*prob U S x σ =
      V σ (x ⟨0,hs⟩)*∏ i ∈ univ.erase (⟨0,hs⟩ : ↥S), (U.read σ i.val).mass (x i) := by
  have he : prob U S x σ = (U.read σ 0).mass (x ⟨0,hs⟩)*
      ∏ i ∈ univ.erase (⟨0,hs⟩ : ↥S), (U.read σ i.val).mass (x i) :=
    (mul_prod_erase univ (fun i : ↥S => (U.read σ i.val).mass (x i)) (mem_univ (⟨0,hs⟩ : ↥S))).symm
  rw [mark,dite_eq_left hs,he,← mul_assoc,div_mul_cancel₀ _ ((U.read σ 0).positive _).ne']

private theorem rest_outside (hU : ∀ i ≠ 0, Outside U Λ i) (x : ↥S → A) (hs : 0 ∈ S) (σ : Ω)
    (η : Pattern 2 Λ) :
    ∏ i ∈ univ.erase (⟨0,hs⟩ : ↥S), (U.read (fillRegion Λ σ η) i.val).mass (x i) =
      ∏ i ∈ univ.erase (⟨0,hs⟩ : ↥S), (U.read σ i.val).mass (x i) :=
  prod_congr rfl fun i hi => hU i.val (fun h => (mem_erase.mp hi).1 (Subtype.ext h)) σ η (x i)

/-- Averaging the hidden function over a region which only the letter at
the origin reads. The difference is a private change with total zero,
for any fixed probability vector. -/
theorem score_average (hg : IsGibbsState betaChi ν)
    (hX : IsBoundedObservable X) (hV : ∀ a, IsBoundedObservable fun σ => V σ a)
    (hU : ∀ i ≠ 0, Outside U Λ i) (c : Law A)
    (S : Finset Site) (x : ↥S → A) :
    ∫ σ, score U X V S x σ ∂ν.toMeasure = ∫ σ, score U (gibbsAverage Λ X) (fun σ a => V σ a+
      ((U.read σ 0).mass a-c.mass a)*(X σ-gibbsAverage Λ X σ)) S x σ ∂ν.toMeasure := by
  have hG := hX.gibbsAverage Λ
  have hp := prob_bounded U S x
  by_cases hs : 0 ∈ S
  · let a := x ⟨0,hs⟩
    have hR := rest_bounded U S x (univ.erase (⟨0,hs⟩ : ↥S))
    have hW : IsBoundedObservable fun σ => (U.read σ 0).mass a :=
      ⟨U.measurable 0 a,1,fun σ => (abs_of_pos ((U.read σ 0).positive a)).trans_le
        ((U.read σ 0).le_one a)⟩
    let R (σ : Ω) := ∏ i ∈ univ.erase (⟨0,hs⟩ : ↥S), (U.read σ i.val).mass (x i)
    have hprob (σ : Ω) : prob U S x σ = (U.read σ 0).mass a*R σ :=
      (mul_prod_erase univ (fun i : ↥S => (U.read σ i.val).mass (x i))
        (mem_univ (⟨0,hs⟩ : ↥S))).symm
    have hzero : ∫ σ, (X σ-gibbsAverage Λ X σ)*R σ ∂ν.toMeasure = 0 :=
      average_out hg hX hR (rest_outside hU x hs)
    have hpoint (σ : Ω) : score U (gibbsAverage Λ X) (fun σ a => V σ a+
        ((U.read σ 0).mass a-c.mass a)*(X σ-gibbsAverage Λ X σ)) S x σ =
        score U X V S x σ-c.mass a*((X σ-gibbsAverage Λ X σ)*R σ) := by
      simp only [score,add_mul,mark_split U _ x hs]
      rw [hprob σ]
      ring
    simp only [hpoint]
    have hi : Integrable (score U X V S x) ν.toMeasure := by
      have he : score U X V S x = fun σ => X σ*prob U S x σ+V σ a*R σ := funext fun σ => by
        rw [score,add_mul,mark_split U V x hs]
      rw [he]
      exact ((hX.mul hp).integrable ν).add (((hV a).mul hR).integrable ν)
    have hj : Integrable (fun σ => (X σ-gibbsAverage Λ X σ)*R σ) ν.toMeasure := by
      simp only [sub_mul]
      exact ((hX.mul hR).integrable ν).sub ((hG.mul hR).integrable ν)
    rw [integral_sub hi (hj.const_mul _),integral_const_mul,hzero,mul_zero,sub_zero]
  · have he (σ : Ω) (η : Pattern 2 Λ) : prob U S x (fillRegion Λ σ η) = prob U S x σ :=
      prod_congr rfl fun i _ => hU i.val (fun h => hs (h ▸ i.property)) σ η (x i)
    simp only [score,mark,dite_eq_right hs,add_zero]
    exact (integral_gibbsAverage_mul hg hX hp he).symm

/-- If no letter reads the region, the average is free of charge. -/
theorem score_unseen (hg : IsGibbsState betaChi ν) (hX : IsBoundedObservable X)
    (hV : ∀ a, IsBoundedObservable fun σ => V σ a) (hU : ∀ i, Outside U Λ i) (S : Finset Site)
    (x : ↥S → A) : ∫ σ, score U X V S x σ ∂ν.toMeasure =
      ∫ σ, score U (gibbsAverage Λ X) V S x σ ∂ν.toMeasure := by
  have hp := prob_bounded U S x
  have hd := average_out hg hX hp fun σ η => prod_congr rfl fun i _ => hU i.val σ η (x i)
  have hG := hX.gibbsAverage Λ
  have h₀ := (hX.mul hp).integrable ν
  have h₁ := (hG.mul hp).integrable ν
  simp only [sub_mul] at hd
  rw [integral_sub h₀ h₁,sub_eq_zero] at hd
  by_cases hs : 0 ∈ S
  · have h₂ := ((hV (x ⟨0,hs⟩)).mul (rest_bounded U S x (univ.erase (⟨0,hs⟩ : ↥S)))).integrable ν
    simp only [score,add_mul,mark_split U _ x hs]
    rw [integral_add h₀ h₂,integral_add h₁ h₂,hd]
  · simpa only [score,mark,dite_eq_right hs,add_zero] using hd

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A} {F : Hilbert q}

/-- The private change may be averaged over the region at once. -/
theorem Reads.average_change (hF : Reads U ν F X V) (hg : IsGibbsState betaChi ν)
    (hX : IsBoundedObservable X) (hV : ∀ a, IsBoundedObservable fun σ => V σ a)
    (hU : ∀ i ≠ 0, Outside U Λ i) :
    Reads U ν F X (fun σ a => gibbsAverage Λ (fun τ => V τ a) σ) := by
  intro S x
  rw [hF S x]
  have hp := prob_bounded U S x
  have h₀ := (hX.mul hp).integrable ν
  by_cases hs : 0 ∈ S
  · have hR := rest_bounded U S x (univ.erase (⟨0,hs⟩ : ↥S))
    have h₁ := ((hV (x ⟨0,hs⟩)).mul hR).integrable ν
    have h₂ := (((hV (x ⟨0,hs⟩)).gibbsAverage Λ).mul hR).integrable ν
    simp only [score,add_mul,mark_split U _ x hs]
    rw [integral_add h₀ h₁,integral_add h₀ h₂]
    exact congrArg (_ + ·) (integral_gibbsAverage_mul hg (hV _) hR (rest_outside hU x hs)).symm
  · simp only [score,mark,dite_eq_right hs]

/-- A letter vector with the averaged hidden function. -/
theorem Reads.average_value (hF : Reads U ν F X V) (hg : IsGibbsState betaChi ν)
    (hX : IsBoundedObservable X) (hV : ∀ a, IsBoundedObservable fun σ => V σ a)
    (hU : ∀ i ≠ 0, Outside U Λ i) (c : Law A) :
    Reads U ν F (gibbsAverage Λ X) (fun σ a => V σ a+
      ((U.read σ 0).mass a-c.mass a)*(X σ-gibbsAverage Λ X σ)) :=
  fun S x => (hF S x).trans (score_average hg hX hV hU c S x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
