module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Dilate

/-! Choose the intermediate wall on a scaled mesh. The mesh
multiplier may change with the rounding of the box radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open StatisticalMechanics PhaseDiagram
open Detection.Positive Detection.Positive.Cross
open Positive.Cross.Signed (Sector Label)
open Selection.Threshold (Fiber)
open Critical Uniqueness
open QFTInfra.Foundation
open Recovery (location)
open Wall.Separation (Window)
open Collar (table)
open Metric (ball)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open Stress.Fixed (IsBoundedObservable prediction prediction_smul)
open Equator.Rigid (Measured)
open Selection.Network.Eliminate (sampleMesh radius_limit)
open Selection.Network.Eliminate.Origin (Middle Signed)
open Selection.Network.Eliminate.Origin.Cap
open scoped Classical Topology

namespace Outer

variable {ν : ProbabilityMeasure Patch.Spin} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s r δ : ℝ}
    {d b C : ℝ} {n N : ℕ → ℕ}

theorem sample (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p)
    (R : Spacing) (hd : 0 < d) :
    Tendsto (fun i => law ν S (probeUnit ν S p)
      (sampleMesh R ⌊(R.val*d) * u i⌋₊)) atTop (𝓝 Q) := by
  let r i := ⌊(R.val*d) * u i⌋₊
  let a := Wall.Separation.Window.mesh h
  let f i := sampleMesh R (r i)
  let v : ℕ → Spacing := fun i => ⟨(f i).val / (a i).val,div_pos (f i).property (a i).property⟩
  let w : Spacing := ⟨d⁻¹,inv_pos.mpr hd⟩
  have hR : 0 < R.val := R.property
  have hr : Tendsto r atTop atTop :=
    (tendsto_nat_floor_mul_atTop _ (mul_pos hR hd)).comp h.strict.tendsto_atTop
  have hv : Tendsto v atTop (𝓝 w) := by
    have hx := ((radius_limit R).comp hr).div (size_limit h (mul_pos hR hd).le)
      (mul_pos hR hd).ne'
    rw [show R.val/(R.val*d) = d⁻¹ by field_simp] at hx
    refine tendsto_subtype_rng.mpr (hx.congr' ?_)
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    exact mul_div_mul_right (f i).val (a i).val (Nat.cast_pos.mpr hi).ne'
  have ha : Vanishing a := vanishing_reciprocal h.strict h.pos
  have hlim := (Equator.Orbit.moving_mesh hν hS hp ha h.limit.1 hv).1
  have he := hw.fixed hν hS hp h.cluster (-Real.log w.val)
  rw [Equator.Orbit.timeAct,Selection.Speed.spacing_neg_log] at he
  rw [he] at hlim
  refine hlim.congr fun i => congrArg (law ν S (probeUnit ν S p)) (Subtype.ext ?_)
  exact div_mul_cancel₀ _ (a i).property.ne'

def Priced (ν : ProbabilityMeasure Patch.Spin) (n N : ℕ → ℕ) (C : ℝ) : Prop :=
  ∀ (X : ∀ i, Selection.Network.Eliminate.Wall.Test (n i)) (M : ℝ), 0 ≤ M →
    (∀ᶠ i in atTop, prediction (X i).val (n i) ≤ M) →
    Signed ν (fun i => (X i).val) N (C*M)

theorem radii (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p) (hd : 0 < d) :
    ∃ b > (0:ℝ), ∃ N : ℕ → ℕ, ∃ a < d, ∃ C ≥ (0:ℝ),
      Tendsto (fun i => (Wall.Separation.Window.mesh h i).val * (N i:ℝ)) atTop (𝓝 a) ∧
      (∀ᶠ i in atTop, ⌊b*u i⌋₊ < N i) ∧ Priced ν (fun i => ⌊b*u i⌋₊) N C := by
  obtain ⟨R,_,C,hC,hm⟩ := Traction.middle hν hS hp hw h.cluster
  have hR : 0 < R.val := R.property
  let n := fun i => ⌊(R.val*d)*u i⌋₊
  have hr : Tendsto n atTop atTop :=
    (tendsto_nat_floor_mul_atTop _ (mul_pos hR hd)).comp h.strict.tendsto_atTop
  obtain ⟨N,a,ha,ha',hN,hP⟩ := hm n hr (sample h hν hS hp hw R hd)
  refine ⟨R.val*d,mul_pos hR hd,N,a*d,by linarith only [hd,mul_lt_mul_of_pos_right ha' hd],
    C,hC,?_,?_,hP⟩
  · have he := (hN.div ((radius_limit R).comp hr) hR.ne').mul (size_limit h (mul_pos hR hd).le)
    rw [show a/R.val*(R.val*d) = a*d by field_simp] at he
    refine he.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with i hi
    have hx : 0 < (sampleMesh R (n i)).val := (sampleMesh R (n i)).property
    have hy : 0 < (n i:ℝ) := Nat.cast_pos.mpr hi
    change ((sampleMesh R (n i)).val * (N i:ℝ)) / ((sampleMesh R (n i)).val * (n i:ℝ)) *
      (_ * (n i:ℝ)) = _
    field_simp
  filter_upwards [hN.eventually_const_lt ha,hr.eventually (eventually_gt_atTop 0)] with i hi hni
  rw [Selection.Network.Eliminate.sampleMesh_val R hni,div_mul_eq_mul_div,
    lt_div_iff₀ (Nat.cast_pos.mpr hni)] at hi
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left hi hR.le)

end Outer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn
end
