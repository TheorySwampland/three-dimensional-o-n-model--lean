module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.RemoveContact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction

/-! Every probe-normalized cluster point has a joint moment family
obtained by a single positive change of unit from a box-normalized mesh.
Retain the mesh estimates needed to compare different cluster points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {μ : FieldLaw 2} {p : RealTest} {M : MomentFamily 2} {n : ℕ}

/-- The box-normalized mesh and the multiplier may depend on the cluster point. -/
def FromMesh (M : MomentFamily 2) : Prop :=
  ∃ (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : ℕ → Spacing)
    (P : MomentFamily 2) (c : Spacing), Mesh.Input ν ∧ Vanishing a ∧
    JointConvergence ν a P jointFilter ∧ M = fun k l => (c.val : ℂ) ^ k • P k l

theorem exists_fromMesh (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hm : μ ∈ clusterLaws ν S p) :
    ∃ M : MomentFamily 2, RepresentsMoments μ M ∧ FromMesh M := by
  have hv := (cluster_unit hν hS hp hm).2
  obtain ⟨a, ha, hl⟩ := hm
  let hi := Mesh.input_of_free hν
  let z := varianceUnit ν hi.positive.twoPoint_nonneg
  obtain ⟨k, ρ, P, W, hk, _, hj, hw⟩ :=
    hi.arbitrary_mesh (Mesh.normalized_of_lattice (lattice_scaled hS z)) a ha
  have ht : HasFieldLimit atTop (fun j => law ν S z ((a ∘ k) j)) ρ := hw.convergence
  have hn : ρ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro hz
    have hx := hw.nondegenerate.2 0 p hp
    rw [hz, integral_dirac] at hx
    simp at hx
  obtain ⟨c, rfl⟩ := (multiple_on_mesh hS (probe_pos hν hS hp) (ha.subseq hk)
    ht.1 hn (hl.comp hk.tendsto_atTop) hv).symm
  have hr : Reconstructs ρ P W := ⟨hw.moments, hw.os, hw.wick, hw.wightman, hw.centered⟩
  exact ⟨_, (reconstructs_smul hr c).1, ν, a ∘ k, P, c, hi, hj.vanishing, hj.joint, rfl⟩

namespace FromMesh

theorem color (h : FromMesh M) (l : Fin 2 → Fin 2) (f : Test 2 2) :
    M 2 l f = if l 0 = l 1 then M 2 (fun _ => 0) f else 0 := by
  obtain ⟨ν, a, P, c, hi, _, hj, rfl⟩ := h
  have ht := hi.reflected.stationary
  have hs := hi.symmetric
  have := hj.neBot
  simp only [smul_apply, smul_eq_mul]
  by_cases he : l 0 = l 1
  · rw [ite_eq_left he]
    congr 1
    refine tendsto_nhds_unique_of_eventuallyEq (hj.tsum l f)
      (hj.tsum (fun _ => 0) f) (Eventually.of_forall fun _ => ?_)
    refine tsum_congr fun z => ?_
    simp only [jointTerm, jointWeight, spinMoment, Fin.prod_univ_two, he]
    rw [hs.coordinate_pair ht (l 1), hs.coordinate_pair ht 0]
  · rw [ite_eq_right he]
    suffices hz : P 2 l f = 0 by rw [hz, mul_zero]
    refine tendsto_nhds_unique_of_eventuallyEq (hj.tsum l f) tendsto_const_nhds
      (Eventually.of_forall fun _ => ?_)
    simp only [jointTerm, jointWeight, spinMoment, Fin.prod_univ_two, hs.coordinate_pair_zero he,
      mul_zero, Complex.ofReal_zero, zero_mul, tsum_zero]

theorem trace_zero (h : FromMesh M) (l : Fin 2 → Fin 2) {f : Test 2 2}
    (hf : HasCompactSupport ⇑f) (hi : (∫ x, pairTrace f x) = 0) :
    Tendsto (fun s => M 2 l (pairCut s 0 1 f)) atTop (𝓝 0) := by
  obtain ⟨ν, a, P, c, hv, ha, hj, rfl⟩ := h
  have hh := hj.pairCut_trace_zero hv.reflected.stationary hv.symmetric hv.positive hv.pressure
    ha l hf hi
  simpa only [smul_apply, smul_eq_mul, mul_zero] using hh.const_mul ((c.val : ℂ) ^ 2)

theorem gap (h : FromMesh M) (l : Fin 2 → Fin 2) (q : Fin n → Fin 2)
    {f : Test 2 2} (hf : HasCompactSupport ⇑f) (g : Test 2 n) :
    Tendsto (fun s => clusterGap M l q (pairCut s 0 1 f) g 0) atTop (𝓝 0) := by
  obtain ⟨ν, a, P, c, hv, ha, hj, rfl⟩ := h
  obtain ⟨_, _, hnear⟩ := nearPair_cut hf
  have hh := (hj.contact_tendsto hv.reflected hv.positive hv.pressure hv.symmetric ha hnear l q g)
    |>.const_mul ((c.val : ℂ) ^ (2+n))
  rw [mul_zero] at hh
  refine hh.congr fun s => ?_
  simp only [clusterGap, smul_apply, smul_eq_mul, pow_add, mul_sub]
  rw [mul_mul_mul_comm ((c.val : ℂ) ^ 2)]

theorem uniform (h : FromMesh M) (k : ℕ) :
    ∃ C : ℝ, ∀ (l : Fin k → Fin 2) (i j : Fin k) (s : ℕ) (f : Test 2 k) (B : ℝ),
      0 ≤ B → (∀ x, ‖f x‖ ≤ B * ∏ t, decay (x t)) → ‖M k l (pairCut s i j f)‖ ≤ C * B := by
  obtain ⟨ν, a, P, c, hv, _, hj, rfl⟩ := h
  refine ⟨‖(c.val : ℂ) ^ k‖ * (growthConstant * (k.factorial : ℝ) ^ 2),
    fun l i j s f B hB hf => ?_⟩
  rw [smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hj.pairCut_bound hv.reflected.stationary hv.positive hv.pressure l i j s f hB hf)
    (norm_nonneg _)

theorem reorder (h : FromMesh M) (l : Fin n → Fin 2) (π : Equiv.Perm (Fin n))
    (i j : Fin n) (s : ℕ) (f : Test 2 n) :
    M n l (pairCut s (π i) (π j) f) =
      M n (l ∘ π) (pairCut s i j (reorderTest π f)) := by
  obtain ⟨ν, a, P, c, _, _, hj, rfl⟩ := h
  rw [smul_apply, smul_apply]
  exact congrArg (_ • ·) (hj.symmetric n l π _ _ fun x => by
    simp [pairCut_apply, reorderTest_apply, Function.comp_def])

end FromMesh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
end
