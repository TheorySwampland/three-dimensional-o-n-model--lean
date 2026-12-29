module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Algebra

/-! # The vacuum is cyclic for the finite digit operators -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory StatisticalMechanics Matrix
open Light.Plane (Whole restrict atom atom_dense atom_empty atom_limit sampleAtom sampleAtom_empty vacuum)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

attribute [local irreducible] Light.Plane.restrict digit

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
  {s : Finset Bit}

private theorem sampled_mask {p : Index} (hp : s ⊆ Patch.total p) (a : Row s) :
    Coarse.act s (Matrix.single a a 1) p (Wave.state.val p) = sampleAtom p a := by
  rw [Coarse.act_of_subset _ hp]
  ext q
  change (Wave.onRegion hp (Matrix.single a a 1) (Wave.state.val p)).ofLp q =
    (sampleAtom p a).ofLp q
  rw [Coarse.single_coord, sampleAtom, dite_eq_left hp]
  change (if Wave.restrictBits hp q = a then (Wave.state.val p).ofLp (Coarse.replace hp a q) else 0) =
    if Wave.restrictBits hp q = a then (Wave.state.val p).ofLp q else 0
  split
  · rename_i h
    rw [← Coarse.replace_unique hp h rfl]
  · rfl

set_option maxHeartbeats 1200000 in
/-- A diagonal matrix unit applied to the vacuum gives its plane cylinder vector. -/
theorem digit_single_vacuum (a : Row s) :
    digit hν s (Matrix.single a a 1) ((vacuum ν).val 0) = atom ν a := by
  let Ω := (vacuum ν).val 0
  let M := Matrix.single a a (1 : ℂ)
  let x₀ : Row (∅ : Finset Bit) := fun _ => false
  have hΩ : Ω = atom ν x₀ := Subtype.ext (atom_empty ν x₀).symm
  have h₀ : Tendsto (fun p => ‖restrict ν p Ω - Wave.state.val p‖) (mesh atTop) (𝓝 0) := by
    rw [hΩ]
    simpa only [sampleAtom_empty] using atom_limit hν atTop x₀
  have h₁ := atom_limit hν atTop a
  have ha : Tendsto (fun p => ‖Coarse.act s M p (restrict ν p Ω) - restrict ν p (atom ν a)‖)
      (mesh atTop) (𝓝 0) := by
    have h := (h₀.const_mul ‖M‖).add h₁
    simp only [mul_zero, zero_add] at h
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [Coarse.eventually_total hν atTop s] with p hp
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Coarse.act s M p (Wave.state.val p)) _).trans (add_le_add ?_ ?_)
    · rw [← map_sub]
      exact ((Coarse.act s M p).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (Coarse.act_bound M p) (norm_nonneg _))
    · rw [show Coarse.act s M p (Wave.state.val p) = sampleAtom p a from sampled_mask hp a,
        norm_sub_rev]
  let y := digit hν s M Ω
  have hy := (digit_strong hν s M atTop Ω).add ha
  rw [zero_add] at hy
  have he := le_of_tendsto_of_tendsto (Coarse.restrict_norm_limit hν atTop (y - atom ν a)) hy
    (.of_forall fun p => by
      change ‖restrict ν p (y - atom ν a)‖ ≤
        ‖Coarse.act s M p (restrict ν p Ω) - restrict ν p y‖ +
          ‖Coarse.act s M p (restrict ν p Ω) - restrict ν p (atom ν a)‖
      rw [map_sub, norm_sub_rev (Coarse.act s M p (restrict ν p Ω)) (restrict ν p y)]
      exact norm_sub_le_norm_sub_add_norm_sub (restrict ν p y)
        (Coarse.act s M p (restrict ν p Ω)) (restrict ν p (atom ν a)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

set_option maxHeartbeats 1100000 in
/-- Vectors obtained from the vacuum by a single finite digit matrix are dense. -/
theorem digit_dense :
    Dense {x : Whole ν | ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ),
      x = digit hν s M ((vacuum ν).val 0)} := by
  let Ω := (vacuum ν).val 0
  let D : Submodule ℂ (Whole ν) :=
    { carrier := {x | ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ), x = digit hν s M Ω}
      zero_mem' := ⟨∅, 0, by rw [digit_zero, _root_.zero_apply]⟩
      add_mem' := by
        rintro x y ⟨s, M, rfl⟩ ⟨t, N, rfl⟩
        let hs : s ⊆ s ∪ t := Finset.subset_union_left
        let ht : t ⊆ s ∪ t := Finset.subset_union_right
        let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row (s ∪ t))
        refine ⟨s ∪ t, e.symm (Wave.onRegion hs M) + e.symm (Wave.onRegion ht N), ?_⟩
        rw [digit_add, _root_.add_apply, digit_extend hν hs M, digit_extend hν ht N]
      smul_mem' := by
        rintro z x ⟨s, M, rfl⟩
        exact ⟨s, z • M, by rw [digit_smul, _root_.smul_apply]⟩ }
  change Dense (D : Set (Whole ν))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  refine top_unique ?_
  rw [← atom_dense ν]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨s, x, rfl⟩
  exact ⟨s, Matrix.single x x 1, (digit_single_vacuum hν x).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
