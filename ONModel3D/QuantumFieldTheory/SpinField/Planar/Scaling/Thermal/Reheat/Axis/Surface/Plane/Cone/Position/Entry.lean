module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Cylinder
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Entry.Finite
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse.Column

/-! A single matrix entry on the true row is tested by cylinder
vectors on both sides. The coefficient equals the local state
at that temperature, with the exterior digit labels matched. -/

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

open Finset
open Recovery.Plane.Sheet.Mirror (replace_test)
open scoped Matrix.Norms.L2Operator

variable (β : Band) {s t : Finset Bit} {p : Index}

theorem finite_single_entry (hd : Disjoint s t) (h : s ∪ t ⊆ Patch.total p)
    (x y : Row s) (a b : Row (s ∪ t)) :
    ⟪sampleAtom β p a, Light.Edge.Coarse.act s (Matrix.single x y 1) p (sampleAtom β p b)⟫_ℂ =
      if Wave.restrictBits subset_union_left a = x ∧ Wave.restrictBits subset_union_left b = y ∧
          Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b then
        (reduction (data (sample β p.2.1)) (s ∪ t) (Patch.total p \ (s ∪ t)) a b : ℂ)
      else 0 := by
  classical
  let hs : s ⊆ Patch.total p := subset_union_left.trans h
  let S := Wave.onRegion hs (Matrix.single x y 1)
  let Q := Wave.restrictBits subset_union_left a = x ∧
    Wave.restrictBits subset_union_left b = y ∧
      Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b
  have hpoint (q : Row (Patch.total p)) :
      ⟪(sampleAtom β p a).ofLp q, (S (sampleAtom β p b)).ofLp q⟫_ℂ =
        if Q then ⟪(sampleAtom β p a).ofLp q, (S (Edge.Coarse.sampleVector β p)).ofLp q⟫_ℂ else 0 := by
    by_cases hqa : Wave.restrictBits h q = a
    · have he : Wave.restrictBits hs q = Wave.restrictBits subset_union_left a :=
        congrArg (Wave.restrictBits subset_union_left) hqa
      by_cases hqx : Wave.restrictBits hs q = x
      · have hr : Wave.restrictBits h (Light.Edge.Coarse.replace hs y q) = b ↔ Q :=
          (replace_test hd h y a b q hqa).trans
            (and_iff_right (he.symm.trans hqx)).symm
        by_cases hQ : Q
        · rw [ite_eq_left hQ]
          congr 1
          simp only [S, Light.Edge.Coarse.single_coord, hqx, ite_true,
            Edge.Coarse.sample_coord β h, ite_eq_left (hr.mpr hQ)]
        · simp only [S, Light.Edge.Coarse.single_coord, hqx, ite_true, Edge.Coarse.sample_coord β h,
            ite_eq_right (fun h => hQ (hr.mp h)), inner_zero_right, ite_eq_right hQ]
      · have hn : ¬ Q := fun hQ => hqx (he.trans hQ.1)
        simp only [S, Light.Edge.Coarse.single_coord, ite_eq_right hqx, inner_zero_right,
          ite_eq_right hn]
    · simp only [Edge.Coarse.sample_coord β h, ite_eq_right hqa, inner_zero_left, ite_self]
  rw [Light.Edge.Coarse.act_of_subset _ hs]
  change ⟪sampleAtom β p a, S (sampleAtom β p b)⟫_ℂ =
    if Q then (_ : ℂ) else 0
  by_cases hQ : Q
  · rw [ite_eq_left hQ]
    have hpair : ⟪sampleAtom β p a, S (sampleAtom β p b)⟫_ℂ =
        ⟪sampleAtom β p a, S (Edge.Coarse.sampleVector β p)⟫_ℂ := by
      rw [PiLp.inner_apply,PiLp.inner_apply]
      exact Finset.sum_congr rfl fun q _ => (hpoint q).trans (ite_eq_left hQ)
    let z := Wave.restrictBits subset_union_right a
    have ha : a = Light.Edge.Coarse.join hd x z := by
      apply (split hd rfl).injective
      rw [(split hd rfl).apply_symm_apply]
      exact Prod.ext hQ.1 rfl
    have hb : b = Light.Edge.Coarse.join hd y z := by
      apply (split hd rfl).injective
      rw [(split hd rfl).apply_symm_apply]
      exact Prod.ext hQ.2.1 hQ.2.2.symm
    rw [hpair,ha,hb]
    exact Edge.Coarse.single_inner β hd h x y z
  · rw [ite_eq_right hQ,PiLp.inner_apply]
    exact Finset.sum_eq_zero fun q _ => (hpoint q).trans (ite_eq_right hQ)
set_option maxHeartbeats 900000 in
theorem single_entry (hd : Disjoint s t)
    (x y : Row s) (a b : Row (s ∪ t)) (T : Whole β →L[ℂ] Whole β)
    (hT : ∀ (l : Filter ℕ) (v : Whole β),
      Tendsto (fun p => ‖Light.Edge.Coarse.act s (Matrix.single x y 1) p (restrict β p v) -
        restrict β p (T v)‖) (mesh l) (𝓝 0)) :
    ⟪Light.Plane.atom (XY.freeState β) a, T (Light.Plane.atom (XY.freeState β) b)⟫_ℂ =
      if Wave.restrictBits subset_union_left a = x ∧ Wave.restrictBits subset_union_left b = y ∧
          Wave.restrictBits subset_union_right a = Wave.restrictBits subset_union_right b then
        (localState (data (XY.freeState β)) (s ∪ t) a b : ℂ)
      else 0 := by
  classical
  let M : Matrix (Row s) (Row s) ℂ := Matrix.single x y 1
  let u := Light.Plane.atom (XY.freeState β) a
  let v := Light.Plane.atom (XY.freeState β) b
  let A (p : Index) := Light.Edge.Coarse.act s M p
  let f (p : Index) := ⟪sampleAtom β p a, A p (sampleAtom β p b)⟫_ℂ
  let g (p : Index) := ⟪restrict β p u, restrict β p (T v)⟫_ℂ
  have hact : Tendsto (fun p => ‖A p (sampleAtom β p b) - restrict β p (T v)‖)
      (mesh atTop) (𝓝 0) := by
    have ht := ((atom_limit β atTop b).const_mul ‖M‖).add (hT atTop v)
    simp only [mul_zero,zero_add] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ht
    refine (norm_sub_le_norm_sub_add_norm_sub _ (A p (restrict β p v)) _).trans
      (add_le_add_left ?_ _)
    rw [← map_sub,norm_sub_rev]
    exact ((A p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (Light.Edge.Coarse.act_bound M p) (norm_nonneg _))
  have hg : Tendsto g (mesh atTop) (𝓝 ⟪u,T v⟫_ℂ) := by
    have h := (tendsto_const_nhds (x := u)).inner (𝕜 := ℂ)
      (return_limit β atTop (T v))
    simpa only [g,ContinuousLinearMap.adjoint_inner_right] using h
  have hdiff : Tendsto (fun p => ‖f p-g p‖) (mesh atTop) (𝓝 0) := by
    have h := hact.add ((atom_limit β atTop a).const_mul ‖T v‖)
    simp only [mul_zero,add_zero] at h
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [Edge.Coarse.eventually_total β atTop (s ∪ t)] with p hp
    have he : f p-g p = ⟪sampleAtom β p a, A p (sampleAtom β p b) -
          restrict β p (T v)⟫_ℂ +
        ⟪sampleAtom β p a - restrict β p u, restrict β p (T v)⟫_ℂ := by
      rw [inner_sub_right,inner_sub_left,sub_add_sub_cancel]
    rw [he]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (Edge.norm_sampleAtom_le β p hp a))
    · calc
        _ ≤ ‖sampleAtom β p a - restrict β p u‖ * ‖restrict β p (T v)‖ :=
          norm_inner_le_norm _ _
        _ ≤ ‖sampleAtom β p a - restrict β p u‖ * ‖T v‖ :=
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
        (reduction (data (sample β p.2.1)) (s ∪ t) (Patch.total p \ (s ∪ t)) a b : ℂ))
        (mesh atTop) (𝓝 (localState (data (XY.freeState β)) (s ∪ t) a b : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto).comp
        (Edge.Coarse.reduction_limit β atTop a b)
    refine h.congr' ?_
    filter_upwards [Edge.Coarse.eventually_total β atTop (s ∪ t)] with p hp
    exact (ite_eq_left hq).symm.trans (finite_single_entry β hd hp x y a b).symm
  · rw [ite_eq_right hq]
    refine (tendsto_const_nhds : Tendsto (fun _ : Index => (0:ℂ)) (mesh atTop) (𝓝 0)).congr' ?_
    filter_upwards [Edge.Coarse.eventually_total β atTop (s ∪ t)] with p hp
    exact ((finite_single_entry β hd hp x y a b).trans (ite_eq_right hq)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position
end
