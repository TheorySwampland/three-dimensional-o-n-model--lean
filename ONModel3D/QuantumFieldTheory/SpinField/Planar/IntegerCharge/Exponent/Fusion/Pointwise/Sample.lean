module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Site

/-! Sampling a separated signed configuration on the reflected grid
gives its spin reading in the limit. Each leg carries one field unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Critical Scaling Scaling.Collision NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Basic
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {u : Marks}

theorem sample_limit (h : Magnetic ν S z μ Δ) (hi : (support u).Nodup) :
    Tendsto (fun j => ∫ σ, value z j u σ ∂ν.toMeasure) atTop (𝓝 (spin ν z u)) := by
  obtain ⟨P, N, rfl⟩ := lists u
  have hd := lists_nodup.mp hi
  rw [spin_list h hd]
  refine (Spot.tendsto_list_read h.toInput hd (x := sample) tendsto_id
    (fun y _ => site_limit y)).ofReal.congr fun j => ?_
  rw [Complex.ofReal_mul, Complex.ofReal_pow, ← siteMoment_real h.free,
    siteMoment, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only [value, eval, Multiset.map_coe, Multiset.prod_coe, List.prod_map_mul,
    List.map_const', List.prod_replicate, List.map_map, Function.comp_def, map_mul,
    map_pow, Complex.conj_ofReal, pow_add]
  exact mul_mul_mul_comm _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
