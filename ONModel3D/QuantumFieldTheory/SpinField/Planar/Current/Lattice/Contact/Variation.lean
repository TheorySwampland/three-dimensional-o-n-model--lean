module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Angle
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Current
import ONModel3D.StatisticalMechanics.Stiffness.Generator.Basis
import ONModel3D.StatisticalMechanics.Stiffness.Generator.Unit
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Rotating the spins in a smeared field

For a compact test the lattice field is a finite sum. The derivative
under a local rotation replaces the test by its variation. The product
rule changes one test at a time in a magnetic word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram.Infrared
open scoped InnerProductSpace

variable {z : Spacing → Spacing} {F : LatticeFamily} {a : Spacing} {ξ : RealTest}
  {f : SpinTest 2} {n : ℕ} {w : Fin n → SpinTest 2}

theorem generator_eq : Current.generator = Stiffness.basicRotation (N := 2) 0 1 := by
  ext1 v
  rw [Stiffness.Generator.basicRotation_apply]
  rfl

theorem generator_skew : Current.generator.adjoint = -Current.generator := by
  rw [generator_eq]
  exact Stiffness.basicRotation_skew _ _

/-- The one-parameter group of unit charge. -/
def rotation : Generator 2 := Stiffness.Ward.generator Current.generator generator_skew

theorem variation_apply (ξ : RealTest) (f : SpinTest 2) (p : Point 2) :
    variation ξ f p = -(ξ p • Current.generator (f p)) := by
  change -(SchwartzMap.smulLeftCLM (SpinSpace 2) ξ
    (SchwartzMap.postcompCLM Current.generator f) p) = _
  rw [SchwartzMap.smulLeftCLM_apply_apply ξ.hasTemperateGrowth]
  rfl

theorem variation_compact (hf : HasCompactSupport ⇑f) (ξ : RealTest) :
    HasCompactSupport ⇑(variation ξ f) := by
  refine hf.mono fun p hp h => hp ?_
  rw [variation_apply, h, map_zero, smul_zero, neg_zero]

theorem exists_sites (a : Spacing) (hf : HasCompactSupport ⇑f) :
    ∃ s : Finset Site, ∀ x ∉ s, f (position a x) = 0 :=
  ⟨(finite_sites a hf).toFinset, fun _ hx => image_eq_zero_of_notMem_tsupport fun h =>
    hx ((finite_sites a hf).mem_toFinset.mpr h)⟩

/-- The exact finite sum defining the field on a compact test. -/
theorem field_eq_sum (hF : IsLatticeField z F) {s : Finset Site}
    (hs : ∀ x ∉ s, f (position a x) = 0) (σ : SpinConfiguration 2) :
    F a σ f = ∑ x ∈ s, a.val ^ 3 * (z a).val * ⟪f (position a x), (σ x).val⟫_ℝ := by
  refine ((hF a).2 σ f).unique (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
  change a.val ^ 3 * (z a).val * ⟪f (position a x), (σ x).val⟫_ℝ = 0
  rw [hs x hx, inner_zero_left, mul_zero]

theorem continuous_field (hF : IsLatticeField z F) (a : Spacing) (hf : HasCompactSupport ⇑f) :
    Continuous fun σ : SpinConfiguration 2 => F a σ f := by
  obtain ⟨s, hs⟩ := exists_sites a hf
  simp only [field_eq_sum hF hs]
  exact continuous_finsetSum _ fun x _ => continuous_const.mul
    (continuous_const.inner (Stiffness.Ward.continuous_site x))

theorem hasDerivAt_field (hF : IsLatticeField z F) (hξ : HasCompactSupport ⇑ξ)
    (hf : HasCompactSupport ⇑f) (t : ℝ) (σ : SpinConfiguration 2) :
    HasDerivAt (fun r => F a (flow rotation (angle a ξ hξ) r σ) f)
      (F a (flow rotation (angle a ξ hξ) t σ) (variation ξ f)) t := by
  obtain ⟨s, hs⟩ := exists_sites a hf
  have hv : ∀ x ∉ s, variation ξ f (position a x) = 0 := fun x hx => by
    rw [variation_apply, hs x hx, map_zero, smul_zero, neg_zero]
  simp only [field_eq_sum hF hs, field_eq_sum hF hv]
  refine HasDerivAt.fun_sum fun x _ => ?_
  refine ((HasDerivAt.inner ℝ (hasDerivAt_const t (f (position a x)))
    (hasDerivAt_flow rotation (angle a ξ hξ) t σ x)).const_mul _).congr_deriv ?_
  rw [inner_zero_left, add_zero, real_inner_smul_right, variation_apply, inner_neg_left,
    real_inner_smul_left, Stiffness.Ward.skew_inner generator_skew, angle_apply,
    show rotation.op = Current.generator from rfl]
  ring

/-- Change the test in one slot by the infinitesimal rotation. -/
def varied (ξ : RealTest) (w : Fin n → SpinTest 2) (k : Fin n) : Fin n → SpinTest 2 :=
  Function.update w k (variation ξ (w k))

theorem varied_compact (hw : ∀ k, HasCompactSupport ⇑(w k)) (ξ : RealTest) (k j : Fin n) :
    HasCompactSupport ⇑(varied ξ w k j) := by
  rcases eq_or_ne j k with rfl | h
  · rw [varied, Function.update_self]
    exact variation_compact (hw j) ξ
  · rw [varied, Function.update_of_ne h]
    exact hw j

theorem continuous_word (hF : IsLatticeField z F) (a : Spacing)
    (hw : ∀ k, HasCompactSupport ⇑(w k)) :
    Continuous fun σ : SpinConfiguration 2 => ∏ k, F a σ (w k) :=
  continuous_finsetProd _ fun k _ => continuous_field hF a (hw k)

theorem hasDerivAt_word (hF : IsLatticeField z F) (hξ : HasCompactSupport ⇑ξ)
    (hw : ∀ k, HasCompactSupport ⇑(w k)) (t : ℝ) (σ : SpinConfiguration 2) :
    HasDerivAt (fun r => ∏ k, F a (flow rotation (angle a ξ hξ) r σ) (w k))
      (∑ k, ∏ j, F a (flow rotation (angle a ξ hξ) t σ) (varied ξ w k j)) t := by
  refine (HasDerivAt.fun_finsetProd fun k _ =>
    hasDerivAt_field hF hξ (hw k) t σ).congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), smul_eq_mul, mul_comm]
  congr 1
  · rw [varied, Function.update_self]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [varied, Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
