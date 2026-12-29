module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Definition
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Total variation of a joint density from finitely many tests

A finite alphabet on one side approximates the density in mean. The
covariances with the letters then control its distance to the constant one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Decouple

open MeasureTheory
open Recovery.Block.Compact (Joint Approx)

theorem slice {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y} [SFinite μ]
    {F : X × Y → ℝ} (hF : Measurable F) : Measurable fun x => ∫ y, F (x,y) ∂μ :=
  hF.stronglyMeasurable.integral_prod_right'.measurable

variable {Ω : Type} {mA mB : MeasurableSpace Ω} [m : MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {K : Ω × Ω → ℝ} {c g : Ω → ℝ} {δ η : ℝ} {N : ℕ}

theorem mass (h : Joint μ mA mB K) : ∫ q, K q ∂μ.prod μ = 1 := by
  have h := h.test (fun _ => 1) (@measurable_const _ _ _ (mA.prod mB) _)
    fun _ => ⟨zero_le_one,le_rfl⟩
  simpa using h.symm

/-- The conditional density of one letter has small distance to its probability. -/
theorem letter (h : Joint μ mA mB K) (hA : mA ≤ m) (hB : mB ≤ m) (hc : Measurable[mB] c)
    (hc' : ∀ y, c y ∈ Set.Icc (0:ℝ) 1)
    (hw : ∀ φ : Ω → ℝ, Measurable[mA] φ → (∀ x, φ x ∈ Set.Icc (0:ℝ) 1) →
      |(∫ σ, φ σ * c σ ∂μ) - (∫ σ, φ σ ∂μ) * ∫ σ, c σ ∂μ| ≤ δ) :
    ∫ x, |(∫ y, K (x,y) * c y ∂μ) - ∫ y, c y ∂μ| ∂μ ≤ 2*δ := by
  let p := ∫ y, c y ∂μ
  let k : Ω → ℝ := fun x => ∫ y, K (x,y) * c y ∂μ
  have hF : Measurable[mA.prod mB] fun q : Ω × Ω => K q * c q.2 :=
    h.measurable.mul (hc.comp (@measurable_snd Ω Ω mA mB))
  have hk : Measurable[mA] k := @slice Ω Ω mA m μ _ _
    (hF.mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono hB)) le_rfl)
  have hcm : Measurable c := hc.mono hB le_rfl
  have hKc : Integrable (fun q : Ω × Ω => K q * c q.2) (μ.prod μ) := by
    refine h.integrable.mul_bdd (c := 1) (hcm.comp measurable_snd).aestronglyMeasurable
      (.of_forall fun q => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hc' q.2).1]
    exact (hc' q.2).2
  have hki : Integrable k μ := hKc.integral_prod_left
  have hd : Integrable (fun x => k x - p) μ := hki.sub (integrable_const p)
  have hcov (φ : Ω → ℝ) (hφ : Measurable[mA] φ) (hφ' : ∀ x, φ x ∈ Set.Icc (0:ℝ) 1) :
      Integrable (fun x => φ x * (k x - p)) μ ∧ |∫ x, φ x * (k x - p) ∂μ| ≤ δ := by
    have hφm : AEStronglyMeasurable φ μ := (hφ.mono hA le_rfl).aestronglyMeasurable
    have hb : ∀ᵐ x ∂μ, ‖φ x‖ ≤ 1 := .of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hφ' x).1]
      exact (hφ' x).2
    have hφk : Integrable (fun x => φ x * k x) μ := hki.bdd_mul hφm hb
    have hφi : Integrable φ μ := (integrable_const (1:ℝ)).mono' hφm hb
    refine ⟨hd.bdd_mul hφm hb,?_⟩
    have ht := h.test (fun q => φ q.1 * c q.2)
      ((hφ.comp (@measurable_fst Ω Ω mA mB)).mul (hc.comp (@measurable_snd Ω Ω mA mB)))
      fun q => ⟨mul_nonneg (hφ' _).1 (hc' _).1,(mul_le_mul (hφ' _).2 (hc' _).2 (hc' _).1
        zero_le_one).trans_eq (one_mul 1)⟩
    have hi : Integrable (fun q : Ω × Ω => K q * (φ q.1 * c q.2)) (μ.prod μ) := by
      have := hKc.bdd_mul (c := 1) (hφm.comp_fst (ν := μ)) (.of_forall fun q => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hφ' q.1).1]
        exact (hφ' q.1).2)
      exact this.congr (.of_forall fun q => by ring)
    rw [integral_prod _ hi] at ht
    have he : (∫ x, ∫ y, K (x,y) * (φ x * c y) ∂μ ∂μ) = ∫ x, φ x * k x ∂μ := by
      refine integral_congr_ae (.of_forall fun x => ?_)
      change _ = φ x * ∫ y, K (x,y) * c y ∂μ
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun y => by ring)
    have hs : (∫ x, φ x * (k x - p) ∂μ) = (∫ σ, φ σ * c σ ∂μ) - (∫ σ, φ σ ∂μ) * p := by
      simp only [mul_sub]
      rw [integral_sub hφk (hφi.mul_const p),integral_mul_const]
      exact congrArg (· - _) (he.symm.trans ht.symm)
    rw [hs]
    exact hw φ hφ hφ'
  have hset : MeasurableSet[mA] {x | p ≤ k x} := hk measurableSet_Ici
  have hset' : MeasurableSet[mA] {x | k x < p} := hk measurableSet_Iio
  have hone (E : Set Ω) (x : Ω) : E.indicator (fun _ => (1:ℝ)) x ∈ Set.Icc (0:ℝ) 1 := by
    by_cases hx : x ∈ E <;> simp [hx]
  obtain ⟨i₁,h₁⟩ := hcov _ ((@measurable_const _ _ _ mA (1:ℝ)).indicator hset) (hone _)
  obtain ⟨i₂,h₂⟩ := hcov _ ((@measurable_const _ _ _ mA (1:ℝ)).indicator hset') (hone _)
  have ha : (∫ x, |k x - p| ∂μ) =
      (∫ x, {x | p ≤ k x}.indicator (fun _ => (1:ℝ)) x * (k x - p) ∂μ) -
        ∫ x, {x | k x < p}.indicator (fun _ => (1:ℝ)) x * (k x - p) ∂μ := by
    rw [← integral_sub i₁ i₂]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rcases le_or_gt p (k x) with hx | hx
    · rw [Set.indicator_of_mem (show x ∈ {x | p ≤ k x} from hx),
        Set.indicator_of_notMem (show x ∉ {x | k x < p} from not_lt.mpr hx),
        abs_of_nonneg (sub_nonneg.mpr hx)]
      ring
    rw [Set.indicator_of_notMem (show x ∉ {x | p ≤ k x} from not_le.mpr hx),
      Set.indicator_of_mem (show x ∈ {x | k x < p} from hx),abs_of_neg (sub_neg.mpr hx)]
    ring
  change ∫ x, |k x - p| ∂μ ≤ _
  rw [ha]
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1]

/-- One letter with an approximate density depending only on the first sample. -/
theorem piece (hK : Integrable K (μ.prod μ)) (hc : Measurable c)
    (hc' : ∀ y, c y ∈ Set.Icc (0:ℝ) 1) (hg : Integrable g μ) :
    Integrable (fun q : Ω × Ω => |K q - g q.1| * c q.2) (μ.prod μ) ∧
    ∫ q, |K q - 1| * c q.2 ∂μ.prod μ ≤ 2 * (∫ q, |K q - g q.1| * c q.2 ∂μ.prod μ) +
      ∫ x, |(∫ y, K (x,y) * c y ∂μ) - ∫ y, c y ∂μ| ∂μ := by
  have hb : ∀ᵐ q ∂μ.prod μ, ‖c q.2‖ ≤ 1 := .of_forall fun q => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hc' q.2).1]
    exact (hc' q.2).2
  have hcm : AEStronglyMeasurable (fun q : Ω × Ω => c q.2) (μ.prod μ) :=
    (hc.comp measurable_snd).aestronglyMeasurable
  have hci : Integrable c μ := (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (hc' y).1]; exact (hc' y).2)
  have hg' : Integrable (fun q : Ω × Ω => g q.1) (μ.prod μ) := hg.comp_fst μ
  have hD : Integrable (fun q : Ω × Ω => |K q - g q.1| * c q.2) (μ.prod μ) :=
    (hK.sub hg').abs.mul_bdd hcm hb
  have hO : Integrable (fun q : Ω × Ω => |g q.1 - 1| * c q.2) (μ.prod μ) :=
    (hg'.sub (integrable_const 1)).abs.mul_bdd hcm hb
  have hL : Integrable (fun q : Ω × Ω => |K q - 1| * c q.2) (μ.prod μ) :=
    (hK.sub (integrable_const 1)).abs.mul_bdd hcm hb
  have hKc : Integrable (fun q : Ω × Ω => K q * c q.2) (μ.prod μ) := hK.mul_bdd hcm hb
  refine ⟨hD,?_⟩
  have h₁ : ∫ q, |K q - 1| * c q.2 ∂μ.prod μ ≤
      (∫ q, |K q - g q.1| * c q.2 ∂μ.prod μ) + ∫ q, |g q.1 - 1| * c q.2 ∂μ.prod μ := by
    rw [← integral_add hD hO]
    refine integral_mono hL (hD.add hO) fun q => ?_
    change _ ≤ |K q - g q.1| * c q.2 + |g q.1 - 1| * c q.2
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (hc' q.2).1
  have h₂ : ∫ q, |g q.1 - 1| * c q.2 ∂μ.prod μ ≤ (∫ q, |K q - g q.1| * c q.2 ∂μ.prod μ) +
      ∫ x, |(∫ y, K (x,y) * c y ∂μ) - ∫ y, c y ∂μ| ∂μ := by
    have hr : Integrable (fun x => |(∫ y, K (x,y) * c y ∂μ) - ∫ y, c y ∂μ|) μ :=
      (hKc.integral_prod_left.sub (integrable_const _)).abs
    rw [integral_prod _ hO,integral_prod _ hD,← integral_add hD.integral_prod_left hr]
    refine integral_mono_ae hO.integral_prod_left (hD.integral_prod_left.add hr) ?_
    filter_upwards [hKc.prod_right_ae,hD.prod_right_ae] with x hx hx'
    have he : (g x - 1) * (∫ y, c y ∂μ) = (∫ y, (g x - K (x,y)) * c y ∂μ) +
        ((∫ y, K (x,y) * c y ∂μ) - ∫ y, c y ∂μ) := by
      have hs : (∫ y, (g x - K (x,y)) * c y ∂μ) =
          g x * (∫ y, c y ∂μ) - ∫ y, K (x,y) * c y ∂μ := by
        simp only [sub_mul]
        rw [integral_sub (hci.const_mul _) hx,integral_const_mul]
      rw [hs]
      ring
    have hp : 0 ≤ ∫ y, c y ∂μ := integral_nonneg fun y => (hc' y).1
    change (∫ y, |g x - 1| * c y ∂μ) ≤ (∫ y, |K (x,y) - g x| * c y ∂μ) + _
    rw [integral_const_mul]
    calc
      _ = |(g x - 1) * ∫ y, c y ∂μ| := by rw [abs_mul,abs_of_nonneg hp]
      _ ≤ |∫ y, (g x - K (x,y)) * c y ∂μ| + _ := he ▸ abs_add_le _ _
      _ ≤ _ := by
        refine add_le_add ((abs_integral_le_integral_abs).trans_eq ?_) le_rfl
        exact integral_congr_ae (.of_forall fun y => by
          dsimp only
          rw [abs_mul,abs_of_nonneg (hc' y).1,abs_sub_comm])
  linarith only [h₁,h₂]

theorem total (h : Joint μ mA mB K) (hA : mA ≤ m) (hB : mB ≤ m) (ha : Approx μ mB K N η)
    (hw : ∀ φ ψ : Ω → ℝ, Measurable[mA] φ → Measurable[mB] ψ → (∀ x, φ x ∈ Set.Icc (0:ℝ) 1) →
      (∀ x, ψ x ∈ Set.Icc (0:ℝ) 1) →
        |(∫ σ, φ σ * ψ σ ∂μ) - (∫ σ, φ σ ∂μ) * ∫ σ, ψ σ ∂μ| ≤ δ) :
    ∫ q, |K q - 1| ∂μ.prod μ ≤ 2*η + N*(2*δ) := by
  obtain ⟨f,hf,g,hg,hη⟩ := ha
  let c (i : Fin N) (y : Ω) : ℝ := if f y = i then 1 else 0
  have hcm (i) : Measurable[mB] (c i) :=
    Measurable.ite (hf (measurableSet_singleton i)) (@measurable_const _ _ _ mB _)
      (@measurable_const _ _ _ mB _)
  have hc' (i y) : c i y ∈ Set.Icc (0:ℝ) 1 := by
    unfold c
    split_ifs <;> simp
  have hs (i) := piece h.integrable ((hcm i).mono hB le_rfl) (hc' i) (hg i)
  have hl (i) := letter h hA hB (hcm i) (hc' i) fun φ hφ hφ' => hw φ (c i) hφ (hcm i) hφ' (hc' i)
  have hb (i : Fin N) : ∀ᵐ q ∂μ.prod μ, ‖c i q.2‖ ≤ 1 := .of_forall fun q => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hc' i q.2).1]
    exact (hc' i q.2).2
  have hL (i : Fin N) : Integrable (fun q : Ω × Ω => |K q - 1| * c i q.2) (μ.prod μ) :=
    (h.integrable.sub (integrable_const 1)).abs.mul_bdd
      (((hcm i).mono hB le_rfl).comp measurable_snd).aestronglyMeasurable (hb i)
  have he : (∫ q, |K q - 1| ∂μ.prod μ) = ∑ i, ∫ q, |K q - 1| * c i q.2 ∂μ.prod μ := by
    rw [← integral_finsetSum _ fun i _ => hL i]
    exact integral_congr_ae (.of_forall fun q => by simp [c])
  have he' : (∫ q, |K q - g (f q.2) q.1| ∂μ.prod μ) =
      ∑ i, ∫ q, |K q - g i q.1| * c i q.2 ∂μ.prod μ := by
    rw [← integral_finsetSum _ fun i _ => (hs i).1]
    exact integral_congr_ae (.of_forall fun q => by simp [c])
  rw [he]
  rw [he'] at hη
  have hq := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    (hs i).2.trans (add_le_add le_rfl (hl i))
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hq
  linarith only [hq,hη]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Decouple
end
