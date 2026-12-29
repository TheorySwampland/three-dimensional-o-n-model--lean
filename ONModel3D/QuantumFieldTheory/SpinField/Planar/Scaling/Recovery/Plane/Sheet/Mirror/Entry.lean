module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Entry.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Cylinder
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Reduction

/-! The actual whole-plane matrix entry of a fixed digit matrix unit
is the corresponding entry of the local square-root state. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Filter Finset MeasureTheory UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Plane (Bit data sample)
open Scaling.Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

set_option maxHeartbeats 900000 in
theorem single_entry (hν : IsFreeBoundaryState betaChi ν) (hd : Disjoint s t)
    (x y : Row s) (a b : Row (s ∪ t)) (T : Plane.Whole ν →L[ℂ] Plane.Whole ν)
    (hT : ∀ (l : Filter ℕ) (v : Plane.Whole ν),
      Tendsto (fun p => ‖Edge.Coarse.act s (Matrix.single x y 1) p (Plane.restrict ν p v) -
        Plane.restrict ν p (T v)‖) (mesh l) (𝓝 0)) :
    ⟪Plane.atom ν a, T (Plane.atom ν b)⟫_ℂ =
      if Wave.restrictBits subset_union_left a = x ∧ Wave.restrictBits subset_union_left b = y ∧
          Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b then
        (localState (data ν) (s ∪ t) a b : ℂ)
      else 0 := by
  classical
  let M : Matrix (Row s) (Row s) ℂ := Matrix.single x y 1
  let u := Plane.atom ν a
  let v := Plane.atom ν b
  let A (p : Index) := Edge.Coarse.act s M p
  let f (p : Index) := ⟪Plane.sampleAtom p a, A p (Plane.sampleAtom p b)⟫_ℂ
  let g (p : Index) := ⟪Plane.restrict ν p u, Plane.restrict ν p (T v)⟫_ℂ
  have hact : Tendsto (fun p => ‖A p (Plane.sampleAtom p b) - Plane.restrict ν p (T v)‖)
      (mesh atTop) (𝓝 0) := by
    have ht := ((Plane.atom_limit hν atTop b).const_mul ‖M‖).add (hT atTop v)
    simp only [mul_zero,zero_add] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ht
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A p (Plane.restrict ν p v)) _).trans
      (add_le_add_left ?_ _)
    rw [← map_sub,norm_sub_rev]
    exact ((A p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Edge.Coarse.act_bound M p) (norm_nonneg _))
  have hg : Tendsto g (mesh atTop) (𝓝 ⟪u,T v⟫_ℂ) := by
    have h := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
      (Plane.return_limit hν atTop (T v))
    simpa only [g,ContinuousLinearMap.adjoint_inner_right] using h
  have hdiff : Tendsto (fun p => ‖f p-g p‖) (mesh atTop) (𝓝 0) := by
    have h := hact.add ((Plane.atom_limit hν atTop a).const_mul ‖T v‖)
    simp only [mul_zero,add_zero] at h
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [Edge.Coarse.eventually_total hν atTop (s ∪ t)] with p hp
    have he : f p-g p = ⟪Plane.sampleAtom p a, A p (Plane.sampleAtom p b) -
          Plane.restrict ν p (T v)⟫_ℂ +
        ⟪Plane.sampleAtom p a - Plane.restrict ν p u, Plane.restrict ν p (T v)⟫_ℂ := by
      rw [inner_sub_right,inner_sub_left,sub_add_sub_cancel]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (Edge.norm_sampleAtom_le p hp a))
    · calc
        _ ≤ ‖Plane.sampleAtom p a - Plane.restrict ν p u‖ * ‖Plane.restrict ν p (T v)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖Plane.sampleAtom p a - Plane.restrict ν p u‖ * ‖T v‖ :=
          mul_le_mul_of_nonneg_left (Edge.Coarse.restrict_le p (T v)) (norm_nonneg _)
        _ = _ := by rw [norm_sub_rev, mul_comm]
  have hf : Tendsto f (mesh atTop) (𝓝 ⟪u,T v⟫_ℂ) := by
    have h₀ : Tendsto (fun p => f p-g p) (mesh atTop) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hdiff)
    simpa only [sub_add_cancel,zero_add] using h₀.add hg
  apply tendsto_nhds_unique hf
  by_cases hq : Wave.restrictBits subset_union_left a = x ∧
      Wave.restrictBits subset_union_left b = y ∧
      Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b
  · rw [ite_eq_left hq]
    have h : Tendsto (fun p : Index =>
        (reduction (data (sample p.2.1)) (s ∪ t) (Patch.total p \ (s ∪ t)) a b : ℂ))
        (mesh atTop) (𝓝 (localState (data ν) (s ∪ t) a b : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp
        (Edge.Coarse.reduction_limit hν atTop a b)
    refine h.congr' ?_
    filter_upwards [Edge.Coarse.eventually_total hν atTop (s ∪ t)] with p hp
    exact (ite_eq_left hq).symm.trans (finite_single_entry hd hp x y a b).symm
  · rw [ite_eq_right hq]
    refine (tendsto_const_nhds : Tendsto (fun _ : Index => (0:ℂ)) (mesh atTop) (𝓝 0)).congr' ?_
    filter_upwards [Edge.Coarse.eventually_total hν atTop (s ∪ t)] with p hp
    exact ((finite_single_entry hd hp x y a b).trans (ite_eq_right hq)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
