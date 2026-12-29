module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Row

/-! The moment of the total need only be propagated at its initial
order. The same cut comparison works with the constant weight one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {b : Length.Band} {A : Cost} {r n t k p : ℕ} {B K T : ℝ}

namespace Local

variable (h : Local b A)
include h

theorem continuous_total (r n t : ℕ) : Continuous (total A r n t) :=
  continuous_finsetSum _ (fun i _ => h.row_continuous r t i)

theorem total_nonneg (r n t : ℕ) (σ : Ω) : 0 ≤ total A r n t σ :=
  Finset.sum_nonneg fun i _ => h.row_nonneg r t i σ

theorem total_read (ht : n ≤ t) (hr : 2*r ≤ n) :
    DependsOn (total A r n t) (Tower.wall t : Set Site) := by
  intro σ τ he
  exact Finset.sum_congr rfl (fun i _ => h.read ht hr i he)

theorem total_le (r n t : ℕ) (σ : Ω) :
    total A r n (256*t) σ ≤
      ∫ τ, total A r n t τ ∂(updateLaw b (box (2*(256*t))) σ).toMeasure := by
  unfold total
  rw [integral_finsetSum _ fun i _ =>
    (h.row_continuous r t i).integrable_of_hasCompactSupport (.of_compactSpace _)]
  exact Finset.sum_le_sum fun i _ => h.row_le r t i σ

theorem total_power (ha : Passage K) (ht : n ≤ t) (hn : 1 ≤ n) (hr : 2*r ≤ n)
    (hk : 1 ≤ k) :
    (∫ σ, total A r n (256*t) σ ^ k ∂(Spatial.reference b (256*t) 0).toMeasure) ≤
      K * ∫ σ, total A r n t σ ^ k ∂(Spatial.reference b t 0).toMeasure := by
  have hl := ha b t (hn.trans ht) _ _ (fun _ => 1)
    (h.continuous_total r n (256*t)) (h.continuous_total r n t) continuous_const
    (h.total_nonneg _ _ _) (fun _ => zero_le_one) (h.total_read ht hr)
    (fun _ _ _ => rfl) (h.total_le _ _ _) (2*k) (by omega)
  simpa only [pow_mul,Real.sq_sqrt (h.total_nonneg _ _ _ _),mul_one,
    integral_const,probReal_univ,one_smul] using hl

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower
end
