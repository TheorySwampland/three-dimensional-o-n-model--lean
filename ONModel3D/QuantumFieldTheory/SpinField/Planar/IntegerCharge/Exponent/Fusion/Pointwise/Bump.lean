module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Eval

/-! Split the signed configuration into its positive and negative
lists. Distinct positions give one separated moment limit for both
lists, independently of the ordering within each sign. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Basic Critical Scaling Scaling.Collision Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {n : ℕ}

theorem bump_limit (h : Magnetic ν S z μ Δ) (p : Fin n → Sign) {x : Config 2 n}
    (hx : Function.Injective x) :
    Tendsto (fun j => ∫ ω, probe p (fun i => Collision.Split.bump (x i) j) ω ∂μ.toMeasure)
      atTop (𝓝 (spin ν z (tags p x))) := by
  obtain ⟨P,N,he⟩ := lists (tags p x)
  have hi : (P ++ N).Nodup := by
    rw [← lists_nodup, ← he, support_tags, Multiset.coe_nodup, List.nodup_ofFn]
    exact hx
  rw [he, spin_list h hi]
  refine (Spot.tendsto_list_bump h.toInput hi).congr fun j => ?_
  unfold Collision.moment
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have hp := eval_tags p x (fun y => magnetic ω (Collision.Split.bump y j))
  rw [he] at hp
  simpa only [probe, eval, Multiset.map_coe, Multiset.prod_coe, List.map_map,
    Function.comp_def] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
