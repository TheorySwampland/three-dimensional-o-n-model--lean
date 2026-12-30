module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Algebra

/-! Finite digit matrix units applied to the thermal vacuum span the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram Matrix
open Equator.Loop.Time Equator.Loop.Time.Light
open Light.Plane (atom atom_dense atom_empty)
open Surface.Plane (Whole restrict unitVector atom_limit sampleAtom sampleAtom_empty)
open Surface.Plane.Edge (digit digit_strong digit_extend digit_zero digit_add digit_smul)
open Surface.Plane.Edge.Coarse (sampleVector)
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open scoped Topology Matrix.Norms.L2Operator

attribute [local irreducible] Surface.Plane.restrict Surface.Plane.Edge.digit

variable (β : Length.Band) {s : Finset Bit}

private theorem sampled_mask {p : Index} (hp : s ⊆ Patch.total p) (a : Row s) :
    Light.Edge.Coarse.act s (Matrix.single a a 1) p (sampleVector β p) = sampleAtom β p a := by
  rw [Light.Edge.Coarse.act_of_subset _ hp]
  ext q
  change (Wave.onRegion hp (Matrix.single a a 1) (sampleVector β p)).ofLp q =
    (sampleAtom β p a).ofLp q
  rw [Light.Edge.Coarse.single_coord, sampleAtom, dite_eq_left hp]
  change (if Wave.restrictBits hp q = a then (sampleVector β p).ofLp (Light.Edge.Coarse.replace hp a q) else 0) =
    if Wave.restrictBits hp q = a then (sampleVector β p).ofLp q else 0
  split
  · rename_i h
    rw [← Light.Edge.Coarse.replace_unique hp h rfl]
  · rfl

set_option maxHeartbeats 2000000 in
/-- A diagonal matrix unit applied to the vacuum gives its plane cylinder vector. -/
theorem digit_single_vacuum (a : Row s) :
    digit β s (Matrix.single a a 1) (unitVector β) = atom (XY.freeState β) a := by
  let Ω := unitVector β
  let M := Matrix.single a a (1 : ℂ)
  let x₀ : Row (∅ : Finset Bit) := fun _ => false
  have hΩ : Ω = atom (XY.freeState β) x₀ := Subtype.ext (atom_empty (XY.freeState β) x₀).symm
  have h₀ : Tendsto (fun p => ‖restrict β p Ω - sampleVector β p‖) (mesh atTop) (𝓝 0) := by
    rw [hΩ]
    simpa only [sampleAtom_empty,sampleVector] using atom_limit β atTop x₀
  have h₁ := atom_limit β atTop a
  have ha : Tendsto (fun p => ‖Light.Edge.Coarse.act s M p (restrict β p Ω) - restrict β p (atom (XY.freeState β) a)‖)
      (mesh atTop) (𝓝 0) := by
    have h := (h₀.const_mul ‖M‖).add h₁
    simp only [mul_zero, zero_add] at h
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [Surface.Plane.Edge.Coarse.eventually_total β atTop s] with p hp
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Light.Edge.Coarse.act s M p (sampleVector β p)) _).trans (add_le_add ?_ ?_)
    · rw [← map_sub]
      exact ((Light.Edge.Coarse.act s M p).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (Light.Edge.Coarse.act_bound M p) (norm_nonneg _))
    · rw [show Light.Edge.Coarse.act s M p (sampleVector β p) = sampleAtom β p a from sampled_mask β hp a,
        norm_sub_rev]
  let y := digit β s M Ω
  have hy := (digit_strong β s M atTop Ω).add ha
  rw [zero_add] at hy
  have he := le_of_tendsto_of_tendsto (Surface.Plane.Edge.Coarse.restrict_norm_limit β atTop (y - atom (XY.freeState β) a)) hy
    (.of_forall fun p => by
      change ‖restrict β p (y - atom (XY.freeState β) a)‖ ≤
        ‖Light.Edge.Coarse.act s M p (restrict β p Ω) - restrict β p y‖ +
          ‖Light.Edge.Coarse.act s M p (restrict β p Ω) - restrict β p (atom (XY.freeState β) a)‖
      rw [map_sub, norm_sub_rev (Light.Edge.Coarse.act s M p (restrict β p Ω)) (restrict β p y)]
      exact norm_sub_le_norm_sub_add_norm_sub (restrict β p y)
        (Light.Edge.Coarse.act s M p (restrict β p Ω)) (restrict β p (atom (XY.freeState β) a)))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp he)

set_option maxHeartbeats 2000000 in
/-- Vectors obtained from the vacuum by a single finite digit matrix are dense. -/
theorem digit_dense :
    Dense {x : Whole β | ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ),
      x = digit β s M (unitVector β)} := by
  let Ω := unitVector β
  let D : Submodule ℂ (Whole β) :=
    { carrier := {x | ∃ (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ), x = digit β s M Ω}
      zero_mem' := ⟨∅, 0, by rw [digit_zero, _root_.zero_apply]⟩
      add_mem' := by
        rintro x y ⟨s, M, rfl⟩ ⟨t, N, rfl⟩
        let hs : s ⊆ s ∪ t := Finset.subset_union_left
        let ht : t ⊆ s ∪ t := Finset.subset_union_right
        let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row (s ∪ t))
        refine ⟨s ∪ t, e.symm (Wave.onRegion hs M) + e.symm (Wave.onRegion ht N), ?_⟩
        rw [digit_add, _root_.add_apply, digit_extend β hs M, digit_extend β ht N]
      smul_mem' := by
        rintro z x ⟨s, M, rfl⟩
        exact ⟨s, z • M, by rw [digit_smul, _root_.smul_apply]⟩ }
  change Dense (D : Set (Whole β))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  refine top_unique ?_
  rw [← atom_dense (XY.freeState β)]
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨s, x, rfl⟩
  exact ⟨s, Matrix.single x x 1, (digit_single_vacuum β x).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
