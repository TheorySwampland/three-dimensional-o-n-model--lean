module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Geometry
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The source after a spherical reflection or a special chart change has an integrable optical majorant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay

open Filter Real Set MeasureTheory
open QFTInfra.Foundation (Point Config radius)
open Motion
open scoped Topology

variable {g : Point 2 → Point 2} {k : Point 2 → ℝ}

open Equator.Quiet.Sphere (turn turn_ne turn_twice factor_pos chord)
open UniqueCFT (specialDenom sqLength)

theorem optical_turn (a : Point 2) : Optical (turn a) (Equator.Quiet.Sphere.factor a) := by
  have hk : Measurable (Equator.Quiet.Sphere.factor a) :=
    measurable_const.div (((Stress.Geometry.continuous_radius.comp
      (continuous_id.sub continuous_const)).pow 2).measurable)
  have hg : Measurable (turn a) := by
    rw [show turn a = fun z => Equator.Quiet.Sphere.factor a z • (z-a) + a from
      funext (Equator.Quiet.Sphere.turn_affine a)]
    exact (hk.smul (measurable_id.sub measurable_const)).add measurable_const
  refine optical_of_inverse a _ hg hk (fun y h => ⟨factor_pos (turn_ne h),turn_twice a y⟩)
    ⟨0,fun z hz => ?_⟩
  have he : z ≠ a := by
    intro h
    simp [h,Equator.Quiet.Sphere.factor,radius] at hz
  rw [base_turn he,add_zero]

private theorem off_pole {b z : Point 2} (h : z ≠ UniqueCFT.Kelvin.inv b) :
    0 < specialDenom b z := by
  by_cases hz : z = 0
  · simp [hz,specialDenom,sqLength]
  rw [← Reflect.denominator hz]
  have hn : UniqueCFT.Kelvin.inv z ≠ b := fun he => h (by rw [← he,UniqueCFT.Kelvin.inv_inv])
  exact mul_pos (UniqueCFT.sqLength_pos (sub_ne_zero.mpr hn)) (UniqueCFT.sqLength_pos hz)

private theorem base_mapped {q : Point 2} {u S : ℝ} (hs : 0 < S) (z : Point 2)
    (hz : 0 < denominator q z u) :
    Motion.base (S • path q z u) ≤ Motion.base z + log (S / denominator q z u) +
      log ((1+quadratic (u • q)+S^2)/S) := by
  have hq := quadratic_nonneg (u • q)
  have hw := quadratic_nonneg z
  have hi := quadratic_nonneg (S • path q z u)
  have hh : denominator q z u ≤ (1+quadratic (u • q))*(1+quadratic z) := by
    rw [denominator_eq]
    exact mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (div_nonneg (chord_mem ..).1 (by norm_num)))
  apply Real.exp_le_exp.mp
  rw [exp_add,exp_add,Motion.base,Motion.base,exp_log (by positivity),
    exp_log (by positivity),exp_log (by positivity),exp_log (by positivity),
    quadratic_smul,quadratic_path]
  field_simp
  linarith only [hh,sq_nonneg S]

theorem optical_mapped (t : ℝ) {s : ℝ} (hs : 0 < s) (x : Point 2) (u : ℝ) :
    Optical (mapped t s x u) (multiplier t s x u) := by
  let S := chartScale t s x
  let q := atPoint s x
  let b := (-(-u/4)) • q
  let p := S • UniqueCFT.Kelvin.inv b
  let f := fun y : Point 2 => path q (S⁻¹ • y) (-u)
  have hS : 0 < S := chartScale_pos t hs x
  have hv : Measurable quadratic :=
    (Stress.Geometry.continuous_radius.measurable.pow_const 2).div_const _
  have hm (v : ℝ) : Measurable (fun y => denominator q y v) := by
    unfold denominator dotProduct
    fun_prop
  have hf : Measurable f := by
    change Measurable ((fun y => path q y (-u)) ∘ fun y => S⁻¹ • y)
    unfold path
    exact ((hm _).inv.smul (measurable_id.add ((measurable_const.mul hv).smul
      measurable_const))).comp ((measurable_const (a := S⁻¹)).smul (measurable_id (α := Point 2)))
  refine optical_of_inverse p f hf (measurable_const.div (hm _)) ?_
    ⟨_,fun z hz => base_mapped hS z (denom_of_multiplier hz)⟩
  intro y hy
  have hd : 0 < denominator q (S⁻¹ • y) (-u) := by
    rw [denominator_special]
    refine off_pole fun he => hy ?_
    change y = S • UniqueCFT.Kelvin.inv b
    rw [← show S⁻¹ • y = UniqueCFT.Kelvin.inv b from he,smul_inv_smul₀ hS.ne']
  have hn : 0 < denominator q (f y) u := by
    have he := denominator_reverse hd
    rw [neg_neg] at he
    exact (inv_pos.mpr hd).trans_eq he.symm
  refine ⟨multiplier_pos t hs hn,?_⟩
  have he := path_reverse hd
  rw [neg_neg] at he
  change S • path q (path q (S⁻¹ • y) (-u)) u = y
  rw [he,smul_inv_smul₀ hS.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Decay
end
