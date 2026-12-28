module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Speed
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! At the minimum allowed speed on the odd part of a half turn,
the generator squares to minus the identity. The proof uses the
dyadic chord inequality and its first variation within the odd part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin

open StressTensor.Unitarity Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Turn

variable {J : E →ₗ[ℝ] E} (R : Turn J) {u : E}

theorem norm (t : ℝ) (v : E) : ‖R.move t v‖ = ‖v‖ := by
  have he := R.isometry t v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he

theorem deriv (t : ℝ) (v : E) :
    HasDerivAt (fun s => R.move s v) (J (R.move t v)) t := by
  have h : HasDerivAt (fun s => R.move s (R.move t v)) (J (R.move t v)) (t - t) :=
    sub_self t ▸ R.velocity (R.move t v)
  simpa only [← R.add, sub_add_cancel] using h.comp_sub_const t t

theorem commute (t : ℝ) (v : E) : R.move t (J v) = J (R.move t v) := by
  let L := (R.move t).mkContinuous 1 (fun x => by rw [R.norm, one_mul])
  have hv : HasDerivAt (fun s => R.move t (R.move s v)) (R.move t (J v)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 (R.velocity v)
  simp only [← R.add t, add_comm t, R.add _ t] at hv
  exact hv.unique (R.velocity _)

theorem lower {r : ℝ} (hr : 0 ≤ r) (hu : R.move (r * (π / 2)) u = -u) :
    2 * ‖u‖ ≤ r * ‖J u‖ := by
  let f := fun s => R.move (r * s) u
  have hs : Shear.Angle.Stationary f := by
    intro x y t
    simp only [f, mul_add, add_comm _ (r*t), R.add (r*t), R.isometry]
  have hp : f π = f 0 := by
    simp only [f, mul_zero, R.zero,
      show r * π = r * (π/2) + r * (π/2) by ring, R.add, hu, map_neg, neg_neg]
  have hd : HasDerivAt f (r • J u) 0 := by
    simpa only [Function.comp_def, mul_one, mul_zero, R.zero] using
      (R.deriv (r * 0) u).scomp 0 ((hasDerivAt_id' (0:ℝ)).const_mul r)
  have ht := Shear.Angle.quarter hs hp hd
  simpa only [f, hu, mul_zero, R.zero, sub_eq_add_neg, ← neg_add, ← two_smul ℝ, norm_neg, norm_smul,
    Real.norm_of_nonneg hr, Real.norm_of_nonneg zero_le_two] using ht

theorem quarter (hu : R.move (π/2) u = -u) : 2 * ‖u‖ ≤ ‖J u‖ := by
  simpa only [one_mul] using R.lower (r := 1) zero_le_one (u := u) (by simpa only [one_mul])

theorem half (hu : R.move π u = -u) : ‖u‖ ≤ ‖J u‖ := by
  exact le_of_mul_le_mul_left (R.lower (r := 2) zero_le_two (by rwa [show 2 * (π / 2) = π by ring]))
    zero_lt_two

theorem square (skew : ∀ v w, ⟪J v,w⟫ = -⟪v,J w⟫)
    (hu : R.move π u = -u) (he : ‖J u‖ = ‖u‖) : J (J u) = -u := by
  let w := J (J u) + u
  have hw : R.move π w = -w := by
    simp only [w, map_add, R.commute, hu, map_neg, neg_add]
  let f := fun t : ℝ => ⟪J u + t • J w,J u + t • J w⟫ - ⟪u + t • w,u + t • w⟫
  have hm : IsLocalMin f 0 := by
    apply IsMinOn.isLocalMin (s := Set.univ) _ (Filter.univ_mem)
    intro t _
    have h := R.half (u := u + t • w) (by simp only [map_add, map_smul, hu, hw, neg_add,
      smul_neg])
    change f 0 ≤ f t
    simp only [f, zero_smul, add_zero, real_inner_self_eq_norm_sq, he, sub_self, sub_nonneg]
    simpa only [map_add, map_smul] using pow_le_pow_left₀ (norm_nonneg _) h 2
  have hd (a b : E) : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const b).const_add a
  have hz := hm.hasDerivAt_eq_zero (((hd _ _).inner ℝ (hd _ _)).sub ((hd _ _).inner ℝ (hd _ _)))
  simp only [zero_smul, add_zero, real_inner_comm (J u) (J w), real_inner_comm u w] at hz
  have hz' : ⟪w,w⟫ = 0 := by
    rw [show w = J (J u) + u from rfl, inner_add_left]
    change ⟪J (J u),w⟫ + ⟪u,w⟫ = 0
    rw [skew]
    linarith only [hz]
  exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hz')

end Turn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin
end
