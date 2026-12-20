module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery.Product

/-! Each weighted monomial is recovered from the projected law
alone. This represents the full mixed polynomial comparison in the
last paragraph of continuity/resample.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery

open MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record pr continuous_pr measurable_pr)
open Replacement (Controlled)
open scoped unitInterval Topology InnerProductSpace

variable {N : ℕ+} {i j : Fin N}

variable {k : ℕ} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem gap_signed (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hν : Controlled β ν) (hs : Saturated i j β ν) (H : C(Record i j,ℝ)) (p : Fin k → Site) :
    Tendsto (fun D => gap i j β ν D H (product D p)) atTop (𝓝 0) := by
  have hh (U : Record i j) : 0 ≤ (‖H‖ • (1 : C(Record i j,ℝ)) + H) U := by
    simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.one_apply,
      smul_eq_mul,mul_one]
    have hh := H.norm_coe_le_norm U
    rw [Real.norm_eq_abs] at hh
    linarith [(abs_le.mp hh).1]
  have ht := (gap_product h hb hm hν hs hh p).sub
    ((gap_product h hb hm hν hs (H := 1) (fun _ => zero_le_one) p).const_mul ‖H‖)
  simpa only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,
    add_sub_cancel_left,mul_zero,sub_zero] using ht

theorem product_window {D : Finset Site} (p : Fin k → Site)
    (hp : Finset.univ.image p ⊆ D) (i : Fin N) (τ : SpinConfiguration N) :
    product D p (window D i τ) = ∏ r, (square i τ (p r)).val := by
  rw [product_apply]
  exact Finset.prod_congr rfl fun r hr => atSite_window (hp (Finset.mem_image_of_mem _ hr)) i τ

theorem mixed_limit (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hν : Controlled β ν) (hs : Saturated i j β ν) (H : C(Record i j,ℝ)) (p : Fin k → Site) :
    Tendsto (fun D => ∫ U, H U * prediction β D (product D p) U ∂ν.toMeasure.map (pr i j))
      atTop (𝓝 (∫ τ, H (pr i j τ) * ∏ r, (square i τ (p r)).val ∂ν.toMeasure)) := by
  have ht := (gap_signed h hb hm hν hs H p).add_const
    (∫ τ, H (pr i j τ) * ∏ r, (square i τ (p r)).val ∂ν.toMeasure)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (Finset.univ.image p)] with D hD
  have hc : Continuous fun U => H U * prediction β D (product D p) U :=
    H.continuous.mul (continuous_prediction i j β (product D p).continuous)
  rw [gap_eq,integral_map (measurable_pr i j).aemeasurable hc.aestronglyMeasurable]
  simp only [product_window p hD,sub_add_cancel]

theorem mixed_eq (h : i ≠ j) (hb : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hμ : Controlled β μ) (hν : Controlled β ν)
    (hsμ : Saturated i j β μ) (hsν : Saturated i j β ν)
    (hp : μ.toMeasure.map (pr i j) = ν.toMeasure.map (pr i j))
    (H : C(Record i j,ℝ)) (p : Fin k → Site) :
    (∫ τ, H (pr i j τ) * ∏ r, (square i τ (p r)).val ∂μ.toMeasure) =
      ∫ τ, H (pr i j τ) * ∏ r, (square i τ (p r)).val ∂ν.toMeasure := by
  have ht := mixed_limit h hb hm hμ hsμ H p
  rw [hp] at ht
  exact tendsto_nhds_unique ht (mixed_limit h hb hm hν hsν H p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Recovery
end
