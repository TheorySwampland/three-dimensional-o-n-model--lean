module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Pair

/-! At an arbitrary fixed fraction of the outer radius the inner
prediction can first be read on a smaller cube. This yields an
interior representative of the pulled-back exterior magnetic vector.
Only a bound for the inner prediction itself enters this argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Planar.Recovery
open Planar.Recovery.Strong.Magnetic (info info_le)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Bond (State Observable Magnetic width probe)
open Bond.Single (action_probe)
open Uniqueness Uniqueness.Rank.Radial Uniqueness.Rank.Radial.Wall
open Read (back back_pair cylinder_probe cube_contract resized_cylinder)
open Read.Word.Variable (Origin innerWall Reader)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {ρ M Δ : ℝ}
    {s : Spacing} {w : Magnetic Q}

theorem Input.cube (ha : Input ν p u r X ρ M)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hw : Origin ν hS f h.pos p s X w) (hs : s.val ≤ 1)
    {U : Set (QFTInfra.Foundation.Point 2)} {F : Bond.Test} (hF : Cylinder U F) :
    |⟪w,probe Q F⟫_ℝ| ≤ M*(s.val/8)^(-ρ) * ‖restrict (Dual.cube s) (probe Q F)‖ := by
  have hp : 0 < s.val/8 := div_pos s.property (by norm_num)
  have hl := Dual.box_limit hν hS (vanishing_reciprocal h.strict h.pos)
    h.limit.1 (cluster_competes hν hS hf h.cluster).1
    (Separation.Transfer.rectangular 0 (half_pos hp)) hF
  refine le_of_tendsto_of_tendsto (hw F).abs
    ((hl.mono_left hk).const_mul (M*(s.val/8)^(-ρ))) ?_
  filter_upwards [ha.localize,Dual.Variable.room ha.small ha.late hp,ha.wall_bound hs]
    with i hi hr hb
  have hr' : 1 ≤ (r i:ℝ) := by exact_mod_cast hr.1
  have hg : 2 ≤ width (s.val/8) (u i) := by linarith only [hr',hr.2]
  let a := reciprocal (u i) (h.pos i)
  let A := location a ⁻¹' Dual.cube s
  let Z := Bond.read ν hS f a F
  have he : ⟪innerWall ν s (u i) (X i),Z⟫_ℝ =
      ⟪innerWall ν s (u i) (X i),Dual.boxPrediction A Z⟫_ℝ := by
    rw [innerWall,real_inner_smul_left,real_inner_smul_left,
      real_inner_comm,real_inner_comm (Dual.boxPrediction A Z)]
    exact congrArg (_ * ·) (inner_condExpL2_eq_inner_fun (Cell.information_le A) Z _
      (Dual.Variable.wall_box ν (h.pos i) hg hi hr.2)).symm
  change |⟪innerWall ν s (u i) (X i),Z⟫_ℝ| ≤ _
  rw [he]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem Input.inside (ha : Input ν p u r X ρ M)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (sc : Scales Q Δ) (hw : Origin ν hS f h.pos p s X w) (hs : s.val ≤ 1) :
    AEStronglyMeasurable[info interior] (back sc s w) Q.toMeasure := by
  let B := M*(s.val/8)^(-ρ)
  refine Dual.shared (s := unit) (B := B) hν hS hf h sc
    (restrict_measurable _ _) le_rfl fun y hy => ?_
  let E := {z : Magnetic Q | |⟪back sc s w,z⟫_ℝ| ≤ B * ‖restrict (Dual.cube unit) z‖}
  have hc : Continuous (fun z : Magnetic Q => restrict (Dual.cube unit) z) :=
    continuous_subtypeVal.comp (condExpL2 ℝ ℝ (info_le (Dual.cube unit))).continuous
  have he : IsClosed E := isClosed_le (continuous_const.inner continuous_id).abs
    (continuous_const.mul hc.norm)
  suffices y ∈ closure E by rwa [he.closure_eq] at this
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨Y,hY,hh⟩ := Wall.approximate hy hε
  refine ⟨probe Q Y,?_,hh⟩
  change |⟪back sc s w,probe Q Y⟫_ℝ| ≤ _
  rw [back_pair sc s w (cylinder_probe hY Q),action_probe]
  exact (ha.cube hν hS hf h hk hw hs (resized_cylinder hY Δ s).1).trans
    (mul_le_mul_of_nonneg_left (cube_contract sc s Y)
      (mul_nonneg ha.positive.le (Real.rpow_nonneg (div_nonneg s.property.le (by norm_num)) _)))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
