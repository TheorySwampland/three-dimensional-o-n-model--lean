module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Peripheral
import Mathlib.Tactic.Ring

/-! The single-site exterior range is a subalgebra of the regular tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open scoped RealInnerProductSpace
open MeasureTheory

theorem times_inner (f g z : regular hk) :
    ⟪f.val,(times g z).val⟫ = ⟪(times g f).val,z.val⟫ := by
  rw [L2.inner_def,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [times_ae g z,times_ae g f] with y hy hh
  rw [hy,hh,Pi.mul_apply,Pi.mul_apply]
  simp only [Real.inner_apply]
  ring

theorem fixed_times (e : Estimates hk) (i : Site) (f : regular hk)
    (hf : eliminate e i f = f) (g : regular hk) (hg : eliminate e i g = g) :
    eliminate e i (times f g) = times f g := by
  let y := times f g
  let z := y - eliminate e i y
  have hz : eliminate e i z = 0 := by
    unfold z
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr (eliminate_idem e i y).symm)
  have h (u v : regular hk) : ⟪(eliminate e i u).val,v.val⟫ = ⟪u.val,(eliminate e i v).val⟫ :=
    (residual q i)ᗮ.inner_starProjection_left_eq_right _ _
  have hu : ⟪y.val,z.val⟫ = 0 := by
    unfold y
    rw [← times_inner,← hg,h,← eliminate_outer e i hf,hz]
    change ⟪g.val,(eliminate e i (multiply f 0)).val⟫ = _
    rw [map_zero,map_zero,Submodule.coe_zero,inner_zero_right]
  have he : ⟪(eliminate e i y).val,z.val⟫ = 0 := by
    rw [h,hz,Submodule.coe_zero,inner_zero_right]
  suffices hz : z.val = 0 from (sub_eq_zero.mp (Subtype.ext hz : z = 0)).symm
  rw [← inner_self_eq_zero (𝕜 := ℝ)]
  change ⟪y.val - (eliminate e i y).val,z.val⟫ = _
  rw [inner_sub_left,hu,he,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
