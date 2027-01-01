module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Dual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply duality to the regularized first variation and transfer its density to Cartesian volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

structure Control (z : Point 2) (C : ℝ) (L : (Point 2 → ℝ) → ℝ) : Prop where
  nonneg : 0 ≤ C
  add : ∀ {f g}, SmoothTest f → SmoothTest g → L (f + g) = L f + L g
  smul : ∀ {f}, SmoothTest f → ∀ c : ℝ, L (c • f) = c * L f
  dominated : ∀ {f}, Vanishes z f → |L f| ≤ ∫ q, |f q| * price C z q

private def tests : Submodule ℝ (Point 2 → ℝ) where
  carrier := {f | SmoothTest f}
  add_mem' := fun hf hg => SmoothTest.add hf hg
  zero_mem' := SmoothTest.const 0
  smul_mem' := fun c _ hf => SmoothTest.mul hf c

private theorem test_mem (f : ↥tests) : MemLp f.val 2 Cap.area := by
  have hf : SmoothTest f.val := f.property
  obtain ⟨B,hB⟩ := hf.2
  exact MemLp.of_bound hf.1.continuous.aestronglyMeasurable B
    (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB q)

private def includeTest : ↥tests →ₗ[ℝ] Lp ℝ 2 Cap.area where
  toFun f := (test_mem f).toLp f.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {z : Point 2} {C : ℝ} {L : (Point 2 → ℝ) → ℝ}

private def Control.regular (h : Control z C L) : ↥tests →ₗ[ℝ] ℝ where
  toFun f := L (damp z * f.val)
  map_add' f g := by
    change L (damp z * (f.val + g.val)) = _
    rw [mul_add,h.add (damped z f.property).1 (damped z g.property).1]
  map_smul' c f := by
    change L (damp z * c • f.val) = c * L (damp z * f.val)
    rw [mul_smul_comm,h.smul (damped z f.property).1]

theorem Control.form (h : Control z C L) :
    ∃ k : Point 2 → ℝ, Integrable k ∧
      ∀ f, SmoothTest f → L (damp z * f) = ∫ q, f q * k q := by
  have hb : 0 ≤ density 3 z * C * 128 :=
    mul_nonneg (mul_nonneg (density_pos _ _).le h.nonneg) (by norm_num)
  have ht (f : ↥tests) : |h.regular f| ≤
      density 3 z * C * 128 * ∫ q, |includeTest f q| ∂Cap.area := by
    have hf := damped z (show SmoothTest f.val from f.property)
    have ee : (∫ q, |includeTest f q| ∂Cap.area) = ∫ q, |f.val q| ∂Cap.area :=
      integral_congr_ae ((test_mem f).coeFn_toLp.fun_comp abs)
    rw [ee, ← integral_const_mul, Cap.integral_area]
    refine (h.dominated hf).trans (integral_mono (lower_cost hf _)
      (Cap.integrable_area.mp (((test_mem f).integrable (by norm_num)).abs.const_mul _)) ?_)
    intro q
    dsimp only [Pi.mul_apply]
    rw [abs_mul, abs_of_nonneg (damp_nonneg _ _)]
    convert mul_le_mul_of_nonneg_right (damp_price h.nonneg z q) (abs_nonneg (f.val q))
      using 1 <;> ring
  obtain ⟨k,hi,hk⟩ := dual includeTest h.regular hb ht
  refine ⟨_, Cap.integrable_area.mp hi, fun f hf => ?_⟩
  let x : ↥tests := ⟨f,hf⟩
  refine (hk x).trans ?_
  have ee : (∫ q, includeTest x q * k q ∂Cap.area) = ∫ q, f q * k q ∂Cap.area :=
    integral_congr_ae ((test_mem x).coeFn_toLp.mul (EventuallyEq.refl (ae Cap.area) k))
  rw [ee,Cap.integral_area]
  exact integral_congr_ae (.of_forall fun q => by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
