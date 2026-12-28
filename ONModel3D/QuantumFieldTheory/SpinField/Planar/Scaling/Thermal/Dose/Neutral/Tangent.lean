module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Rank
import Mathlib.Tactic.Module
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Shrinking a smooth insertion does not require boundedness of
its quadratic coefficient. At a fixed base in a convex set, the
linear coefficients of two-sided parabolas form a subspace. In
finite dimension even their matrix readings form a closed space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Filter
open scoped InnerProductSpace Topology

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {y : V}

/-- Velocities with a quadratic correction of unrestricted size. -/
def velocities (hc : Convex ℝ P) (hy : y ∈ P) : Submodule ℝ V where
  carrier := {z | ∃ w : V, ∀ t : ℝ, y + t • z + (t*t) • w ∈ P}
  zero_mem' := ⟨0,by simpa using hy⟩
  add_mem' := by
    rintro x z ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨(2:ℝ) • (u+v),fun t => ?_⟩
    have ht := hc (hu (2*t)) (hv (2*t)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    convert ht using 1
    module
  smul_mem' := by
    rintro c x ⟨w,hw⟩
    refine ⟨(c*c) • w,fun t => ?_⟩
    convert hw (t*c) using 1
    module

end Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : ProperCone ℝ E} {S : Set E} {y z w : E} {ι : Type*} {l : Filter ι} {a : ℝ}

/-- The base dipole may vary along its line. This includes the
case in which that entire projection is zero. -/
theorem rebase (hy : y ∈ C)
    (h : ∀ t : ℝ, a • y + t • z + (t*t) • w ∈ C) :
    z ∈ velocities C.convex hy := by
  let b := max 1 a
  have hb : 0 < b := one_pos.trans_le (le_max_left ..)
  refine ⟨b • w,fun t => ?_⟩
  have hm := C.add_mem (C.smul_mem hy (sub_nonneg.mpr (le_max_right 1 a))) (h (b*t))
  have he : (b-a) • y + (a • y + (b*t) • z + (b*t*(b*t)) • w) =
      b • (y + t • z + (t*t) • (b • w)) := by module
  rw [he] at hm
  have hh := C.smul_mem hm (inv_pos.mpr hb).le
  rw [inv_smul_smul₀ hb.ne'] at hh
  exact hh

theorem word_limit [FiniteDimensional ℝ E] [l.NeBot] (hy : y ∈ C) {v : ι → E} (hv : Tendsto v l (𝓝 z))
    (h : ∀ᶠ i in l, ∃ (c : ℝ) (u : E), ∀ t : ℝ, c • y + t • v i + (t*t) • u ∈ C) :
    ∃ w : E, ∀ t : ℝ, y + t • z + (t*t) • w ∈ C := by
  refine (velocities C.convex hy).isClosed_of_finiteDimensional.mem_of_tendsto hv ?_
  filter_upwards [h] with i hi
  obtain ⟨_,_,hi⟩ := hi
  exact rebase hy hi

private def preserving (C : ProperCone ℝ E) (S : Set E) :=
  {T : E →L[ℝ] E | ∀ y ∈ S, T y ∈ C}

private theorem preserving_convex (C : ProperCone ℝ E) (S : Set E) :
    Convex ℝ (preserving C S) :=
  fun _ hu _ hv _ _ ha hb he y hy => C.convex (hu y hy) (hv y hy) ha hb he

private def readings (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E →L[ℝ] E) →ₗ[ℝ] (E → E → ℝ) where
  toFun T x y := ⟪x,T y⟫_ℝ
  map_add' := by
    intro T U
    funext x y
    exact inner_add_right _ _ _
  map_smul' := by
    intro c T
    funext x y
    exact real_inner_smul_right _ _ _

/-- Weak convergence of just the linear coefficient suffices
to obtain a pointwise compression as in the axis test. -/
theorem compress_limit [FiniteDimensional ℝ E] [l.NeBot] (hg : Generates C S) {F : MatrixElement E}
    {v : ι → E → E → ℝ} (hv : ∀ x y, Tendsto (fun i => v i x y) l (𝓝 (wedge F x y)))
    (h : ∀ᶠ i in l, ∃ T U : E →L[ℝ] E, (∀ x y, ⟪x,T y⟫_ℝ = v i x y) ∧
      ∀ y ∈ S, ∀ t : ℝ, y + t • (T y) + (t*t) • (U y) ∈ C) :
    ∃ T U : E →L[ℝ] E, (∀ x y, ⟪x,T y⟫_ℝ = wedge F x y) ∧
      ∀ y ∈ S, ∀ t : ℝ, y + t • (T y) + (t*t) • (U y) ∈ C := by
  have hi : (1 : E →L[ℝ] E) ∈ preserving C S := fun _ hy => hg.inside hy
  let V := velocities (preserving_convex C S) hi
  let W := V.map (readings E)
  have hm : wedge F ∈ W := by
    have ht : Tendsto v l (𝓝 (wedge F)) :=
      tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr (hv x)
    refine W.isClosed_of_finiteDimensional.mem_of_tendsto ht ?_
    filter_upwards [h] with i hi
    obtain ⟨T,U,hT,hU⟩ := hi
    exact ⟨T,⟨U,fun t y hy => hU y hy t⟩,funext fun x => funext (hT x)⟩
  obtain ⟨T,⟨U,hU⟩,hT⟩ := hm
  exact ⟨T,U,fun x y => congrFun (congrFun hT x) y,fun y hy t => hU t y hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
