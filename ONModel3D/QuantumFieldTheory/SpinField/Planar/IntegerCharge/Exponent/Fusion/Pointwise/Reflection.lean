module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Eval
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Meet

/-! The sample of a reflected point is exactly the reflected lattice
site on the positive side. Strict positivity also separates the
reflected marks from every point of a second positive configuration. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Basic Scaling.Collision QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reflectTime
open scoped ComplexConjugate

variable {u v : Marks}

private theorem theta_negative {x : Point 2} (hx : 0 < x 0) : theta x 0 < 0 := by
  simpa only [theta,reflectTime,ite_true] using neg_lt_zero.mpr hx

private theorem sample_theta (j : ℕ) {x : Point 2} (hx : 0 < x 0) :
    sample j (theta x) = axisReflection 0 0 (sample j x) := by
  have he : theta (theta x) = x := by
    funext i
    by_cases hi : i = 0 <;> simp [theta,reflectTime,hi]
  rw [sample, ite_eq_right (not_le.mpr (theta_negative hx)), he, sample, ite_eq_left hx.le]

theorem value_pair (z : UnitFn) (j : ℕ) (hu : Above u) (v : Marks) (σ : SpinConfiguration 2) :
    value z j (reflected u + v) σ = conj (value z j u (flip σ)) * value z j v σ := by
  rw [value, value, value, eval_add, eval_reflected]
  refine congrArg (fun c : ℂ => conj c * _) (eval_congr u ?_)
  intro x hx
  simp only [Function.comp_apply, flip, sample_theta j (hu.2 x hx)]

theorem pair_nodup (hu : Above u) (hv : Above v) : (support (reflected u + v)).Nodup := by
  have he : support (reflected u + v) = (support u).map theta + support v := by
    simp only [support, reflected, move, theta, Prod.fst_add, Prod.snd_add, Prod.fst_swap,
      Prod.snd_swap, Multiset.map_add]
    ac_rfl
  rw [he, Multiset.nodup_add]
  refine ⟨hu.1.map reflection_injective, hv.1, Multiset.disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨y,hy',rfl⟩ := Multiset.mem_map.mp hx
  exact (theta_negative (hu.2 y hy')).not_ge (hv.2 _ hy).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
