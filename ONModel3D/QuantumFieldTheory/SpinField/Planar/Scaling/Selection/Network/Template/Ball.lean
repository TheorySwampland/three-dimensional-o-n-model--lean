module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Smooth
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic

/-! A positive radial contraction has a trivial kernel. Its image
places every point word in an arbitrarily small punctured ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template

open Critical Filter QFTInfra.Foundation QFTInfra.CFT Stress Stress.Geometry Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology InnerProductSpace

private theorem orbit_continuous {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (w : Word) :
    ContinuousAt (fun r => orbit G Δ r w) 1 := by
  have h : ContinuousAt (fun r : ℝ => r • w.point) 1 := by fun_prop
  have hg := state_smooth (G := G) hc w.label w.good
  have henergy : ContinuousAt (energy Δ w.length) 1 :=
    (Real.continuousAt_rpow_const _ _ (Or.inl one_ne_zero)).pow _
  have hg' : ContinuousAt (state G Δ w.label) ((1 : ℝ) • w.point) := by
    simpa only [one_smul] using hg.continuousAt
  exact henergy.smul (hg'.comp (f := fun r : ℝ => r • w.point) (x := 1) h)

private theorem eq_zero_of_flow {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ}
    (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) {x : Space G Δ} (hx : flow G Δ t x = 0) : x = 0 := by
  let r (n : ℕ) : ℝ := t ^ ((1/2 : ℝ)^n)
  have hstep (n : ℕ) : r (n+1) = Real.sqrt (r n) := by
    dsimp only [r]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.1.le, pow_succ]
  have hr (n : ℕ) : UnitRadius (r n) :=
    ⟨Real.rpow_pos_of_pos ht.1 _, Real.rpow_le_one ht.1.le ht.2 (by positivity)⟩
  have hzero (n : ℕ) : flow G Δ (r n) x = 0 := by
    induction n with
    | zero => simpa only [r, pow_zero, Real.rpow_one] using hx
    | succ n ih =>
      have hn := flow_norm_sq hc hb (hr n) x
      rw [ih, inner_zero_right, ← hstep n] at hn
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hlim : Tendsto r atTop (𝓝 1) := by
    simpa only [r, Function.comp_def, Real.rpow_zero] using
      (Real.continuousAt_const_rpow (b := 0) ht.1.ne').tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (1/2 : ℝ) < 1))
  refine inner_vector_ext fun w => ?_
  have hpair : Tendsto (fun n => ⟪x, orbit G Δ (r n) w⟫_ℝ) atTop
      (𝓝 ⟪x, vector G Δ w⟫_ℝ) := by
    simpa only [Function.comp_def, orbit_one] using
      tendsto_const_nhds.inner (𝕜 := ℝ) ((orbit_continuous hc w).tendsto.comp hlim)
  rw [inner_zero_left]
  exact tendsto_nhds_unique hpair (tendsto_const_nhds.congr fun n => by
    rw [← flow_vector hc hb (hr n), ← flow_symm hc hb (hr n), hzero n, inner_zero_left])

/-- Point words in any punctured ball about the radial origin linearly span
a dense subspace, using only the radial contraction and its continuity. -/
theorem dense_ball {Q : FieldLaw 2} {Δ b : ℝ}
    (s : Letter.Packet.Field.Radial.System Q Δ) (hb : 0 < b) (hb' : b < 1) :
    Dense ((Submodule.span ℝ (annulus Q Δ 0 b)) : Set (space Q Δ)) := by
  let M := Submodule.span ℝ (annulus Q Δ 0 b)
  let G := magneticExtension (normalizedKernel Q)
  have ht : UnitRadius b := ⟨hb, hb'.le⟩
  have hc := s.geometry.conformal
  have hB := s.geometry.bounded
  have hword (w : Word) : flow G Δ b (vector G Δ w) ∈ M := by
    let v := ht.word w
    have hmem : vector G Δ v ∈ M := Submodule.subset_span ⟨v, fun i => by
      refine ⟨radius_pos (v.nonzero i), ?_⟩
      change radius (b • w.point i) < b
      rw [radius_smul hb.le]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (w.inside i) hb, rfl⟩
    rw [flow_vector hc hB ht, orbit, scaled]
    rw [vector_eq_state G Δ v] at hmem
    exact M.smul_mem _ hmem
  have hperp : Mᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    change x = 0
    apply eq_zero_of_flow hc hB ht
    refine inner_vector_ext fun w => ?_
    rw [flow_symm hc hB ht, inner_zero_left]
    exact M.inner_left_of_mem_orthogonal (hword w) hx
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  rwa [Submodule.topologicalClosure_eq_top_iff]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template
end
