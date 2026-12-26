module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Motion
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Rotation
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Orthogonal changes of variables preserve mass and concentration.
Signed coordinate permutations take either side of a coordinate
plane to the positive time side. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation
open Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv rotationRealTestCLM rotationRealTestCLM_apply)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {f : ℕ → RealTest} {x : Point 2} {u v : RealTest} {i : Fin 3}
  {Q : Matrix (Fin 3) (Fin 3) ℝ}

theorem rotate_window (hQ : Q.transpose * Q = 1) (hu : Window u) :
    Window (rotationRealTestCLM Q hQ u) :=
  ⟨hu.1.comp_homeomorph (rotationPointEquiv Q hQ).toHomeomorph, fun y => hu.2 (Q.mulVec y)⟩

theorem rotate_concentrates (hQ : Q.transpose * Q = 1) (hf : Concentrates f x) :
    Concentrates (fun n => rotationRealTestCLM Q hQ (f n)) ((rotationPointEquiv Q hQ).symm x) := by
  let T := rotationPointEquiv Q hQ
  refine ⟨fun n => ⟨(rotate_window hQ (hf.window n)).1, (rotate_window hQ (hf.window n)).2,
    ((NonGaussian.Harmonic.Magnetic.preserving hQ).integral_comp
      T.toHomeomorph.measurableEmbedding (f n)).trans (hf.1 n).2.2⟩, ?_⟩
  intro ε hε
  have h : ∀ᶠ y in 𝓝 x, radius (T.symm y - T.symm x) < ε :=
    (radius_continuous.comp (T.symm.continuous.sub continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa [radius]))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp h
  filter_upwards [hf.2 δ hδ] with n hn y hy
  have hm : T y ∈ tsupport ⇑(f n) := by
    have sub : Function.support ⇑(rotationRealTestCLM Q hQ (f n)) ⊆ T ⁻¹' tsupport ⇑(f n) :=
      fun _ hp => subset_closure hp
    exact closure_minimal sub ((isClosed_tsupport _).preimage T.continuous) hy
  have hb : dist (T y) x < δ := by rw [dist_eq_norm]; exact (norm_le_radius _).trans_lt (hn _ hm)
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using hd hb

theorem vanish_of_rotation (h : Orbit.Sample ν S z μ Δ U) (hQ : Q.transpose * Q = 1)
    (hv : Vanish μ (fun n => rotationRealTestCLM Q hQ (f n))
      (rotationRealTestCLM Q hQ u) (rotationRealTestCLM Q hQ v)) : Vanish μ f u v := by
  unfold Vanish at hv ⊢
  refine hv.congr fun n => congrArg Complex.re ?_
  exact Orbit.moment_euclidean h.regular.products h.reconstructs hQ 0
    (rotationRealTestCLM Q hQ) (fun p y => by rw [rotationRealTestCLM_apply, add_zero])
    [f n,f n] [u,v]

theorem axis_matrix (i : Fin 3) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Q.transpose * Q = 1 ∧
      ∀ y : Point 2, Q.mulVec y i = y 0 := by
  refine ⟨(Equiv.swap i 0).permMatrix ℝ, ?_, ?_⟩
  · rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  · intro y
    rw [Matrix.permMatrix_mulVec, Function.comp_apply, Equiv.swap_apply_left]

theorem Above.rotate (hu : Above x i u) (hQ : Q.transpose * Q = 1)
    (he : ∀ y : Point 2, Q.mulVec y i = y 0) :
    Above ((rotationPointEquiv Q hQ).symm x) 0 (rotationRealTestCLM Q hQ u) := by
  obtain ⟨hw,t,ht,hs⟩ := hu
  have hx : ((rotationPointEquiv Q hQ).symm x) 0 = x i :=
    (he _).symm.trans (congrFun ((rotationPointEquiv Q hQ).apply_symm_apply x) i)
  exact ⟨rotate_window hQ hw,t,hx.trans_lt ht,fun y hy => (hs _ hy).trans_eq (he y)⟩

theorem Below.rotate (hu : Below x i u) (hQ : Q.transpose * Q = 1)
    (he : ∀ y : Point 2, Q.mulVec y i = -(y 0)) :
    Above ((rotationPointEquiv Q hQ).symm x) 0 (rotationRealTestCLM Q hQ u) := by
  obtain ⟨hw,t,ht,hs⟩ := hu
  have hx : -((rotationPointEquiv Q hQ).symm x) 0 = x i :=
    (he _).symm.trans (congrFun ((rotationPointEquiv Q hQ).apply_symm_apply x) i)
  refine ⟨rotate_window hQ hw, -t, ?_, fun y hy => ?_⟩
  · exact lt_neg.mpr (ht.trans_eq hx.symm)
  · exact neg_lt.mpr ((he y).symm.trans_lt (hs _ hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
