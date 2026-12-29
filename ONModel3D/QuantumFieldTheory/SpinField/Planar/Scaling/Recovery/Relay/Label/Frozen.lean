module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Fiber
import Mathlib.MeasureTheory.Integral.Prod

/-! Freezing the density in each recorded digit cell makes the
remaining exact coordinate redundant for the conditional forecast. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Finset Filter MeasureTheory

variable {X Z C K I : Type*} [MeasurableSpace X] [MeasurableSpace Z]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    {ρ : Measure X} {η : Measure Z} [IsFiniteMeasure ρ] [IsFiniteMeasure η]
    {c : Z → C} {a : C → X → K} {g : X → I} {w : C → X → ℝ}

theorem frozen_forecast (hc : Measurable c) (ha : ∀ k, Measurable (a k)) (hg : Measurable g)
    (hw : ∀ k, Measurable (w k)) {R : ℝ} (hw₀ : ∀ k x, 0 ≤ w k x)
    (hw₁ : ∀ k x, w k x ≤ R) (fallback : I) (i : I) {t : X × Z → ℝ}
    (htm : Measurable t) (htb : ∀ q, |t q| ≤ 1)
    (ht : Function.FactorsThrough t (fun q : X × Z => (a (c q.2) q.1,q.2))) :
    let p (q : X × Z) := weightedMark ρ (w (c q.2)) (a (c q.2)) g fallback
      (a (c q.2) q.1) i
    (∫ q : X × Z, t q * w (c q.2) q.1 * mark g i q.1 ∂ρ.prod η) =
      ∫ q : X × Z, t q * w (c q.2) q.1 * p q ∂ρ.prod η := by
  let p (q : X × Z) := weightedMark ρ (w (c q.2)) (a (c q.2)) g fallback
    (a (c q.2) q.1) i
  have hC : Measurable (fun q : X × Z => c q.2) := hc.comp measurable_snd
  have hW : Measurable (fun q : X × Z => w (c q.2) q.1) := by
    exact (measurable_from_prod_countable_left (f := fun q : X × C => w q.2 q.1) hw).comp
      (measurable_fst.prodMk hC)
  have hA : Measurable (fun q : X × Z => a (c q.2) q.1) := by
    exact (measurable_from_prod_countable_left (f := fun q : X × C => a q.2 q.1) ha).comp
      (measurable_fst.prodMk hC)
  have hP : Measurable p := by
    let f (j : C × K) := weightedMark ρ (w j.1) (a j.1) g fallback j.2 i
    exact (measurable_of_countable f).comp (hC.prodMk hA)
  have hwk (j : C) : Integrable (w j) ρ :=
    integrable_bound (hw j) (.of_forall fun x => (abs_of_nonneg (hw₀ j x)).trans_le (hw₁ j x))
  have hPb (q : X × Z) : |p q| ≤ 1 := by
    have h := weightedMark_probability (ha (c q.2)) hg (hwk (c q.2)) (hw₀ (c q.2))
      fallback (a (c q.2) q.1)
    change |weightedMark ρ (w (c q.2)) (a (c q.2)) g fallback (a (c q.2) q.1) i| ≤ 1
    rw [abs_of_nonneg (h.1 i),← h.2]
    exact single_le_sum (fun j _ => h.1 j) (mem_univ i)
  have hTi : Integrable (fun q : X × Z => t q * w (c q.2) q.1) (ρ.prod η) :=
    integrable_bound (htm.mul hW) (.of_forall fun q => by
      rw [abs_mul,abs_of_nonneg (hw₀ _ _)]
      exact (mul_le_of_le_one_left (hw₀ _ _) (htb q)).trans (hw₁ _ _))
  have h₁ : Integrable (fun q : X × Z => t q * w (c q.2) q.1 * mark g i q.1) (ρ.prod η) :=
    hTi.mul_bdd ((mark_measurable hg i).comp measurable_fst).aestronglyMeasurable
      (.of_forall fun q => (Real.norm_of_nonneg (mark_unit g i q.1).1).trans_le (mark_unit g i q.1).2)
  have h₂ : Integrable (fun q => t q * w (c q.2) q.1 * p q) (ρ.prod η) :=
    hTi.mul_bdd hP.aestronglyMeasurable (.of_forall fun q => (Real.norm_eq_abs _).trans_le (hPb q))
  change (∫ q : X × Z, t q * w (c q.2) q.1 * mark g i q.1 ∂ρ.prod η) =
    ∫ q, t q * w (c q.2) q.1 * p q ∂ρ.prod η
  rw [integral_prod_symm _ h₁,integral_prod_symm _ h₂]
  apply integral_congr_ae
  refine .of_forall fun z => weightedMark_test (ha (c z)) hg (hw₀ (c z)) (hwk (c z)) fallback i ?_
  exact fun x y hxy => ht (show (a (c z) x,z) = (a (c z) y,z) from Prod.ext hxy rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
