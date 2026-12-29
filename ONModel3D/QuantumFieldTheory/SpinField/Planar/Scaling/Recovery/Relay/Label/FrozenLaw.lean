module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Auxiliary
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A density approximation on the digitized ring gives a single
uniform estimate for every label defined on that digit and the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory

variable {X Z C K I : Type*} [mX : MeasurableSpace X] [mZ : MeasurableSpace Z]
    [Fintype C] [mC : MeasurableSpace C] [MeasurableSingletonClass C]
    [Fintype K] [mK : MeasurableSpace K] [MeasurableSingletonClass K]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {ρ : Measure X} {η : Measure Z} [IsFiniteMeasure ρ] [IsFiniteMeasure η]
    {c : Z → C} {a : C → X → K} {g : X → I} {w : C → X → ℝ}
    {f : X × Z → ℝ} {F : I → X × Z → ℝ}

private theorem density_integral {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    {f : Y → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) (g : Y → ℝ) :
    (∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (f x))) = ∫ x, f x * g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal (by simp) g]
  exact integral_congr_ae (.of_forall fun x => by
    change (ENNReal.ofReal (f x)).toReal • g x = f x * g x
    rw [ENNReal.toReal_ofReal (hf₀ x),smul_eq_mul])

theorem frozen_conditioning (hc : Measurable c) (ha : ∀ k, Measurable (a k)) (hg : Measurable g)
    (hw : ∀ k, Measurable (w k)) {R : ℝ} (hw₀ : ∀ k x, 0 ≤ w k x)
    (hw₁ : ∀ k x, w k x ≤ R) (fallback : I) (hf : Measurable f) (hf₀ : ∀ q, 0 ≤ f q)
    (hfi : Integrable f (ρ.prod η)) (hF : ∀ i, Measurable (F i))
    (hFb : ∀ i q, 0 ≤ F i q ∧ F i q ≤ 1) :
    let μ := (ρ.prod η).withDensity (fun q => ENNReal.ofReal (f q))
    let u (q : X × Z) := (a (c q.2) q.1,q.2)
    let v (q : X × Z) := (a (c q.2) q.1,c q.2)
    let L := MeasurableSpace.comap u (mK.prod mZ)
    let L' := MeasurableSpace.comap v (mK.prod mC)
    letI : MeasurableSpace (X × Z) := mX.prod mZ
    |(∫ q, centered (m := mX.prod mZ) μ L' (F (g q.1)) q ∂μ) -
      ∫ q, centered (m := mX.prod mZ) μ L (F (g q.1)) q ∂μ| ≤
      4 * ∫ q, |f q - w (c q.2) q.1| ∂ρ.prod η := by
  let μ := (ρ.prod η).withDensity (fun q => ENNReal.ofReal (f q))
  let W (q : X × Z) := w (c q.2) q.1
  let ν := (ρ.prod η).withDensity (fun q => ENNReal.ofReal (W q))
  let u (q : X × Z) := (a (c q.2) q.1,q.2)
  let v (q : X × Z) := (a (c q.2) q.1,c q.2)
  let L := MeasurableSpace.comap u (mK.prod mZ)
  let L' := MeasurableSpace.comap v (mK.prod mC)
  let _ : MeasurableSpace (X × Z) := mX.prod mZ
  have hc' : Measurable[mX.prod mZ] (fun q : X × Z => c q.2) := hc.comp measurable_snd
  have hA : Measurable[mX.prod mZ] (fun q : X × Z => a (c q.2) q.1) :=
    (measurable_from_prod_countable_left (f := fun q : X × C => a q.2 q.1) ha).comp
      (measurable_fst.prodMk hc')
  have hW : Measurable[mX.prod mZ] W :=
    (measurable_from_prod_countable_left (f := fun q : X × C => w q.2 q.1) hw).comp
      (measurable_fst.prodMk hc')
  have hWi : Integrable W (ρ.prod η) := integrable_bound hW
    (.of_forall fun q => (abs_of_nonneg (hw₀ _ _)).trans_le (hw₁ _ _))
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hfi.2
  have hν : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hWi.2
  have hLm : L ≤ mX.prod mZ := (hA.prodMk measurable_snd).comap_le
  have hLL : L' ≤ L := by
    have hm : Measurable fun q : K × Z => (q.1,c q.2) :=
      measurable_fst.prodMk (hc.comp measurable_snd)
    exact (hm.comp (comap_measurable u)).comap_le
  let p (i : I) (q : X × Z) :=
    weightedMark ρ (w (c q.2)) (a (c q.2)) g fallback (a (c q.2) q.1) i
  have hpm (i : I) : Measurable[L'] (p i) := by
    let q (x : K × C) := weightedMark ρ (w x.2) (a x.2) g fallback x.1 i
    exact (measurable_of_countable q).comp (comap_measurable v)
  have hprob (q : X × Z) : (∀ i, 0 ≤ p i q) ∧ ∑ i, p i q = 1 :=
    weightedMark_probability (ha (c q.2)) hg (integrable_bound (hw (c q.2))
      (.of_forall fun x => (abs_of_nonneg (hw₀ _ _)).trans_le (hw₁ _ _)))
      (hw₀ (c q.2)) fallback (a (c q.2) q.1)
  have htest (i : I) (t : X × Z → ℝ) (ht : Measurable[L] t) (htb : ∀ q, |t q| ≤ 1) :
      (∫ q, t q * mark (g ∘ Prod.fst) i q ∂ν) = ∫ q, t q * p i q ∂ν := by
    dsimp only [ν]
    rw [density_integral _ hW (fun q => hw₀ _ _) (fun q => t q * mark (g ∘ Prod.fst) i q),
      density_integral _ hW (fun q => hw₀ _ _) (fun q => t q * p i q)]
    have h := frozen_forecast (ρ := ρ) (η := η) hc ha hg hw hw₀ hw₁ fallback i (ht.mono hLm le_rfl) htb
      ht.stronglyMeasurable.factorsThrough
    refine (integral_congr_ae (.of_forall fun q => ?_)).trans (h.trans (integral_congr_ae (.of_forall fun q => ?_)))
    · change W q * (t q * mark g i q.1) = t q * W q * mark g i q.1
      ring
    · change t q * W q * p i q = W q * (t q * p i q)
      ring
  have hbound (t : X × Z → ℝ) (ht : Measurable[mX.prod mZ] t) (htb : ∀ q, |t q| ≤ 1) :
      |(∫ q, t q ∂μ) - ∫ q, t q ∂ν| ≤ ∫ q, |f q - W q| ∂ρ.prod η := by
    rw [density_integral _ hf hf₀,density_integral _ hW (fun q => hw₀ _ _)]
    have hb : ∀ᵐ q ∂ρ.prod η, ‖t q‖ ≤ 1 :=
      .of_forall fun q => (Real.norm_eq_abs _).trans_le (htb q)
    rw [← integral_sub (f := fun q => f q * t q) (g := fun q => W q * t q)
      (hfi.mul_bdd ht.aestronglyMeasurable hb) (hWi.mul_bdd ht.aestronglyMeasurable hb)]
    simp only [← sub_mul]
    refine (abs_integral_le_integral_abs ..).trans ?_
    apply integral_mono ((hfi.sub hWi).mul_bdd ht.aestronglyMeasurable hb).abs (hfi.sub hWi).abs
    intro q
    change |(f q - W q) * t q| ≤ |f q - W q|
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (htb q)
  exact auxiliary_conditioning (m := mX.prod mZ) (μ := μ) (ν := ν)
    (D := mX.prod mZ) le_rfl hLm hLL (hg.comp measurable_fst) hpm
    (fun i q => (hprob q).1 i) (fun q => (hprob q).2) htest hbound hF hFb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
