module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Linear.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Map
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! The price inequality is preserved under nonnegative linear
combinations of pairs of readings. No positivity is needed on the
coefficients inside the inequality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Projection (Reading scaleReading)

variable {W : Peak.Windows} {n : ℕ} {G : Site → Site → ℝ} {η K u : ℝ}

theorem paid_sum {I : Type} {D : I →₀ ℝ} (hd : 0 ≤ D) {F H : I → Reading}
    (he : ∀ i ∈ D.support, Paid W n G η K u (F i) (H i)) :
    Paid W n G η K u (fun P N => Cloud.sum D (fun i => F i P N))
      (fun P N => Cloud.sum D (fun i => H i P N)) := by
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hd i) (he i hi).1
  rw [← readMap_apply, ← priceMap_apply, map_sum, map_sum, ← Cloud.sum_const_mul,
    ← Cloud.sum_const_mul D u, ← Cloud.sum_add_fun]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul, abs_of_nonneg (hd i : 0 ≤ D i)]
  exact mul_le_mul_of_nonneg_left (he i hi).2 (hd i)

theorem Paid.scale {F H : Reading} (h : Paid W n G η K u F H) {t : ℝ} (ht : 0 ≤ t) :
    Paid W n G η K u (scaleReading t F) (scaleReading t H) := by
  refine ⟨mul_nonneg ht h.1, ?_⟩
  unfold scaleReading
  rw [← readMap_apply, ← priceMap_apply, map_scale, map_scale,
    readMap_apply, priceMap_apply, abs_mul, abs_of_nonneg ht]
  refine (mul_le_mul_of_nonneg_left h.2 ht).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
