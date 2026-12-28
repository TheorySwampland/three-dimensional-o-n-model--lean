module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Frame
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A physical band isometry yields the individual comparisons, with
the compact set given by the reference unit sphere of the band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold

open Filter Metric Set Transport
open scoped Topology InnerProductSpace

variable {P Q : Fiber} {M ε : ℝ}

theorem PhysicalMap.inner (U : PhysicalMap P Q M ε) {x y : Q.E}
    (hx : x ∈ band Q.heat M) (hy : y ∈ band Q.heat M) :
    ⟪U.move x, U.move y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two x y,
    ← map_add,U.norm _ ((band Q.heat M).add_mem hx hy),U.norm x hx,U.norm y hy]

theorem PhysicalMap.errors (U : PhysicalMap P Q M ε) (hM : 3 ≤ M) (he : 0 ≤ ε)
    {k : ℕ} {x : Fin k → Q.E} (hx : ∀ i, x i ∈ Q.cubic) (ho : Orthonormal ℝ x) :
    Errors P (U.move ∘ x) ε := by
  have hb (i : Fin k) := level_le_band (T := Q.heat) hM (hx i).2
  refine ⟨fun i j => ?_,fun i => ?_,fun i => U.invariant _ (hb i) (ho.1 i) (hx i).1.2⟩
  · rw [Function.comp_apply,Function.comp_apply,U.inner (hb i) (hb j),
      orthonormal_iff_ite.mp ho,sub_self,abs_zero]
    exact he
  · have hh := U.heat _ (hb i) (ho.1 i)
    have hx' : Q.heat (x i) = Real.exp (-3) • x i :=
      Module.End.mem_eigenspace_iff.mp (hx i).2
    rwa [hx',map_smul] at hh

variable {X : Type*} [TopologicalSpace X] {F : X → Fiber}

theorem Physical.frame_size (h : Physical F) (p : X) (k : ℕ) : FrameSizeAt F p k := by
  obtain ⟨M,hM,hm⟩ := h p
  let B := band (F p).heat M
  let : ProperSpace B := FiniteDimensional.proper_real B
  refine ⟨Subtype.val '' sphere (0 : B) 1,
    (isCompact_sphere _ _).image continuous_subtypeVal,fun ε hε => ?_⟩
  filter_upwards [hm ε hε] with q hq x hx ho
  obtain ⟨U⟩ := hq
  refine ⟨U.move ∘ x,fun i => ?_,U.errors hM hε.le hx ho⟩
  have hb := level_le_band (T := (F q).heat) hM (hx i).2
  exact ⟨⟨_,U.maps _ hb⟩,mem_sphere_zero_iff_norm.mpr ((U.norm _ hb).trans (ho.1 i)),rfl⟩

theorem Physical.frameAt (h : Physical F) (p : X) : FrameAt F p :=
  h.frame_size p _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold
