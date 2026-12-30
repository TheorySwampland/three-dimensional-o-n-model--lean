module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Weak.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Action
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Column
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sample

/-! A sample multiplier is diagonal on any cylinder refining its
record. Testing with these cylinders gives the exact weak limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Plane (Bit word)
open Equator.Plane.Bridge (Row Config hit)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole restrict atom sampleAtom atom_ae)
open Equator.Loop.Time.Light.Edge
open Planar.Recovery.Plane.Hole (Reading)
open Planar.Recovery.Plane.Arm
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {s : Finset Bit} {i : ℕ} {u : ℕ → Reading}

private theorem sample_column (p : Index) (hs : s ⊆ Patch.total p) (x : Row s)
    (hu : (u p.1).s ⊆ s) (v : Wave.Layer p) :
    ⟪sampleAtom p x,(Reading.multiplier u).val p v⟫_ℂ =
      ((u p.1).f (Wave.restrictBits hu x) : ℂ) * ⟪sampleAtom p x,v⟫_ℂ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change ⟪(sampleAtom p x).ofLp z,(Law.row (fun p => (u p.1).wave p) p v).ofLp z⟫_ℂ =
    _ * ⟪(sampleAtom p x).ofLp z,v z⟫_ℂ
  rw [Plane.sampleAtom_coord p hs,Law.row_apply,Reading.wave,dite_eq_left (hu.trans hs)]
  split
  next h =>
    rw [← h,RCLike.inner_apply,RCLike.inner_apply,mul_assoc]
    rfl
  simp

attribute [local irreducible] restrict sampleAtom

include hν hW

private theorem column_limit (x : Row s) (v : Whole ν)
    (F : ∀ q : ℕ × ℕ, Wave.Layer (i,q) →L[ℂ] Wave.Layer (i,q)) (hF : ∀ q, ‖F q‖ ≤ 1) {b : ℂ}
    (h : Tendsto (fun q => ⟪restrict ν (i,q) (atom ν x),F q (restrict ν (i,q) v)⟫_ℂ) W (𝓝 b)) :
    Tendsto (fun q => ⟪sampleAtom (i,q) x,F q (restrict ν (i,q) v)⟫_ℂ) W (𝓝 b) := by
  refine move_column (E := fun q => Wave.Layer (i,q)) F
    (fun q => restrict ν (i,q) (atom ν x)) (fun q => restrict ν (i,q) v)
    (fun q => sampleAtom (i,q) x) (fun q => restrict ν (i,q) v) hF
    (fun q => Coarse.restrict_le (i,q) v)
    ((eventually_bits hW s i).mono fun q hq => norm_sampleAtom_le (i,q) hq x)
    ((Plane.atom_limit hν (pure i) x).comp (eventually_row hW i)) ?_ h
  simp only [sub_self,norm_zero,tendsto_const_nhds]

theorem read_inner (x : Row s) (hu : (u i).s ⊆ s) (v : Whole ν) :
    ⟪atom ν x,rowWeak ν W i (Reading.multiplier u) v⟫_ℂ =
      ((u i).f (Wave.restrictBits hu x) : ℂ) * ⟪atom ν x,v⟫_ℂ := by
  have hx := column_limit hν hW x v (i := i) (fun q => (Reading.multiplier u).val (i,q))
    (fun q => Reading.multiplier_norm u (i,q)) (rowWeak_inner ν W i _ _ _)
  have hy : Tendsto (fun q : ℕ × ℕ => ⟪sampleAtom (i,q) x,restrict ν (i,q) v⟫_ℂ) W
      (𝓝 ⟪atom ν x,v⟫_ℂ) := by
    refine column_limit hν hW x v (i := i) (fun _ => 1) (fun _ => ContinuousLinearMap.norm_id_le) ?_
    have hl := (Plane.return_limit hν (pure i) v).comp (eventually_row hW i)
    refine ((tendsto_const_nhds (x := atom ν x)).inner (𝕜 := ℂ) hl).congr fun q => ?_
    exact ContinuousLinearMap.adjoint_inner_right _ _ _
  refine tendsto_nhds_unique hx ((hy.const_mul _).congr' ?_)
  exact (eventually_bits hW s i).mono fun q hq => (sample_column (u := u) (i,q) hq x hu _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate
end
