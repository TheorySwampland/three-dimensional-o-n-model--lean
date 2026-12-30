module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Entry

/-! Uniqueness and linear decomposition of the whole-plane action
of a finite matrix. Both follow from the strong row limits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open Equator.Plane (Bit place data)
open Equator.Plane.Bridge (Row place_zero)

open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable (β : Band) {s : Finset Bit}

abbrev action (β : Band) {s : Finset Bit} (M : Matrix (Row s) (Row s) ℂ) :=
  Edge.digit β s M

set_option maxHeartbeats 900000 in
theorem action_limit (M : Matrix (Row s) (Row s) ℂ) (l : Filter ℕ) (v : Whole β) :
    Tendsto (fun p : Index => ‖Light.Edge.Coarse.act s M p (restrict β p v) -
      restrict β p (action β M v)‖) (mesh l) (𝓝 0) :=
  Edge.digit_strong β s M l v

attribute [local irreducible] Edge.digit

set_option maxHeartbeats 900000 in
theorem action_unique (M : Matrix (Row s) (Row s) ℂ)
    (T : Whole β →L[ℂ] Whole β)
    (hT : ∀ (l : Filter ℕ) (v : Whole β),
      Tendsto (fun p => ‖Light.Edge.Coarse.act s M p (restrict β p v) -
        restrict β p (T v)‖) (mesh l) (𝓝 0)) :
    T = action β M := by
  ext1 v
  have ht := (hT atTop v).add (action_limit β M atTop v)
  rw [zero_add] at ht
  have h₀ : Tendsto (fun p => ‖restrict β p (T v - action β M v)‖) (mesh atTop) (𝓝 0) := by
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ht
    rw [map_sub]
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Light.Edge.Coarse.act s M p (restrict β p v)) _).trans_eq ?_
    rw [norm_sub_rev (restrict β p (T v))]
  have he := tendsto_nhds_unique (Edge.Coarse.restrict_norm_limit β atTop (T v - action β M v)) h₀
  exact sub_eq_zero.mp (norm_eq_zero.mp he)

set_option maxHeartbeats 900000 in
theorem action_sum (M : Matrix (Row s) (Row s) ℂ) :
    action β M = ∑ x, ∑ y, M x y • action β (Matrix.single x y 1) := by
  classical
  symm
  apply action_unique β
  intro l v
  have ht : Tendsto (fun p : Index => ∑ x : Row s, ∑ y : Row s, ‖M x y‖ *
      ‖Light.Edge.Coarse.act s (Matrix.single x y 1) p (restrict β p v) -
        restrict β p (action β (Matrix.single x y 1) v)‖) (mesh l) (𝓝 0) := by
    have h := tendsto_finsetSum (univ : Finset (Row s)) fun x _ =>
      tendsto_finsetSum (univ : Finset (Row s)) fun y _ =>
        (action_limit β (Matrix.single x y 1) l v).const_mul ‖M x y‖
    simpa only [mul_zero,sum_const_zero] using h
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Edge.Coarse.eventually_total β l s] with p hp
  have hM : M = ∑ x : Row s, ∑ y : Row s, M x y • Matrix.single x y 1 := by
    simpa only [Matrix.smul_single,smul_eq_mul,mul_one] using Matrix.matrix_eq_sum_single M
  have hA : Light.Edge.Coarse.act s M p =
      ∑ x : Row s, ∑ y : Row s, M x y • Light.Edge.Coarse.act s (Matrix.single x y 1) p := by
    simp only [Light.Edge.Coarse.act_of_subset _ hp,← Light.Edge.regionHom_apply]
    nth_rw 1 [hM]
    simp only [map_sum,map_smul]
  rw [hA]
  simp only [sum_apply,smul_apply,map_sum,map_smul,
    ← sum_sub_distrib,← smul_sub]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun y _ => norm_smul _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position
end
