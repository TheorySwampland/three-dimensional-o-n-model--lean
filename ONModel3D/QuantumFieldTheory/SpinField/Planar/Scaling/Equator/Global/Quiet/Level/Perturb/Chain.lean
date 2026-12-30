module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Perturb.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Relative.Balance
import UniqueCFT.Conformal.Modular.Tomita
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The chain rule for a third vector. The perturbation acts on the first
row of the pair of the old vector and the third one. There it is again a
perturbation of a cyclic and separating vector, so the relative modular
group with respect to the third vector changes by the same cocycle. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Set
open Relative
open UniqueCFT.Modular
open scoped ComplexConjugate

variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : VonNeumannAlgebra E} {Ω ζ : E}

namespace Relative.Slot

variable (S : Slot E K)

private theorem left_mul (i j k : Fin 2) (X Y : E →L[ℂ] E) :
    S.left i j X * S.left j k Y = S.left i k (X * Y) := S.ext fun j' l x => by
  rw [mul_apply_eq_comp, S.left_put, S.left_put]
  split
  · rw [S.left_put, ite_eq_left rfl]
    rfl
  · rw [map_zero]

private theorem left_mul_ne {i j j' k : Fin 2} (h : j ≠ j') (X Y : E →L[ℂ] E) :
    S.left i j X * S.left j' k Y = 0 := S.ext fun i' l x => by
  rw [mul_apply_eq_comp, S.left_put]
  split
  · rw [S.left_put, ite_eq_right h, zero_apply]
  · rw [map_zero, zero_apply]

private theorem left_one : S.left 0 0 1 + S.left 1 1 1 = 1 := S.ext fun j k x => by
  rw [add_apply, S.left_put, S.left_put, one_apply_eq_self, one_apply_eq_self]
  fin_cases j <;> simp

/-- The first row as a continuous linear map of the entry. -/
private noncomputable def row : (E →L[ℂ] E) →L[ℂ] (K →L[ℂ] K) :=
  ∑ k, (ContinuousLinearMap.compL ℂ K E K (S.put 0 k)) ∘L
    ((ContinuousLinearMap.compL ℂ K E E).flip (ContinuousLinearMap.adjoint (S.put 0 k)))

private theorem row_apply (X : E →L[ℂ] E) : S.row X = S.left 0 0 X := by
  simp only [row, left, sum_apply]
  rfl

/-- The modular group of a pair acts on the first row as the modular group
of the first vector. -/
theorem flow_row (r : Regular M Ω ζ) (t : ℝ) {X : E →L[ℂ] E} (hX : X ∈ M) :
    (S.flow r t).conjStarAlgEquiv (S.left 0 0 X) =
      S.left 0 0 ((unitary (standard r.first r.first') t).conjStarAlgEquiv X) := by
  let σ := (unitary (standard r.first r.first') t).conjStarAlgEquiv X
  have hσ : σ ∈ M := by
    have hc : σ ∈ UniqueCFT.Geometry.Wedge.conjugate (unitary (standard r.first r.first') t) M := by
      rw [UniqueCFT.Geometry.Wedge.mem_conjugate, StarAlgEquiv.symm_apply_apply]
      exact hX
    rwa [automorphism r.first r.first' t] at hc
  have h₀ (x : E) : S.part r 0 0 t (X x) = σ (S.part r 0 0 t x) := by
    rw [S.part_zero r, S.part_zero r]
    change _ = unitary _ t (X ((unitary _ t).symm (unitary _ t x)))
    rw [LinearIsometryEquiv.symm_apply_apply]
    rfl
  obtain ⟨w,hw,hc⟩ := S.exists_cocycle' r t
  have h₁ (x : E) : S.part r 0 1 t (X x) = σ (S.part r 0 1 t x) := by
    let d := S.part r 0 1 t (X x) - σ (S.part r 0 1 t x)
    have hd : w d = 0 := by
      rw [map_sub, ← hc 0, h₀, hc 0]
      exact sub_eq_zero.mpr (DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hw σ hσ) _)
    have hn : ‖d‖ = ‖w d‖ := by
      conv_rhs => rw [← S.part_neg r 0 1 t d, ← hc 0, S.part_norm r]
      conv_lhs => rw [← S.part_neg r 0 1 t d, S.part_norm r]
    rw [hd, norm_zero] at hn
    exact sub_eq_zero.mp (norm_eq_zero.mp hn)
  refine ContinuousLinearMap.ext fun z => ?_
  obtain ⟨y,rfl⟩ := (S.flow r t).surjective z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  refine DFunLike.congr_fun (S.ext (T := (S.flow r t).toContinuousLinearEquiv.toContinuousLinearMap ∘L
    S.left 0 0 X) (T' := S.left 0 0 σ ∘L (S.flow r t).toContinuousLinearEquiv.toContinuousLinearMap)
    fun i k x => ?_) y
  change S.flow r t (S.left 0 0 X (S.put i k x)) = S.left 0 0 σ (S.flow r t (S.put i k x))
  rw [S.flow_put, S.left_put, S.left_put]
  split
  · next hi =>
    subst hi
    rw [S.flow_put]
    congr 1
    fin_cases k
    · exact h₀ x
    · exact h₁ x
  · rw [map_zero]

end Relative.Slot

namespace Perturb.Twist

variable {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω} {V A W : ℂ → E →L[ℂ] E}
    (T : Twist h h' V A W)

include T

/-- The perturbation on the first row of a pair. -/
theorem lift (S : Slot E K) (r : Regular M Ω ζ) :
    Twist (S.cyclic r) (S.cyclic' r) (fun z => S.left 0 0 (V z))
      (fun z => S.left 0 0 (A z) + S.left 1 1 1) (fun z => S.left 0 0 (W z) + S.left 1 1 1) := by
  have hrow {F : ℂ → E →L[ℂ] E} {D : E →L[ℂ] E} {z : ℂ} (hF : HasDerivAt F D z) :
      HasDerivAt (fun z => S.left 0 0 (F z)) (S.left 0 0 D) z := by
    simp only [← S.row_apply]
    exact S.row.hasFDerivAt.comp_hasDerivAt z hF
  have hs (X : E →L[ℂ] E) : I • S.left 0 0 X = S.left 0 0 (I • X) := by
    rw [← S.row_apply, ← S.row_apply, map_smul]
  have hn (X : E →L[ℂ] E) : S.left 0 0 (-X) = -S.left 0 0 X := by
    rw [← S.row_apply, ← S.row_apply, map_neg]
  have h₀ : (0 : Fin 2) ≠ 1 := zero_ne_one
  refine ⟨⟨fun z => ?_,fun z => S.left_mem (T.orbit.mem z) 0 0,fun t z => ?_⟩,fun z => ?_,?_,
    fun z => ?_,fun z => ?_,fun z => ?_,fun z => ?_⟩
  · exact (hrow (T.orbit.entire z).hasDerivAt).differentiableAt
  · rw [T.orbit.move]
    exact (S.flow_row r t (T.orbit.mem z)).symm
  · rw [S.star_left, T.self]
  · rw [T.zero, S.left_one]
  · refine ((hrow (T.deriv z)).add_const (S.left 1 1 1)).congr_deriv ?_
    rw [hs, add_mul, S.left_mul, S.left_mul_ne h₀.symm, add_zero]
  · refine ((hrow (T.back z)).add_const (S.left 1 1 1)).congr_deriv ?_
    rw [hs, mul_add, S.left_mul, S.left_mul_ne h₀, add_zero, hn]
  · rw [add_mul, mul_add, mul_add, S.left_mul, S.left_mul, S.left_mul_ne h₀, S.left_mul_ne h₀.symm,
      T.right, one_mul, add_zero, zero_add, S.left_one]
  · rw [add_mul, mul_add, mul_add, S.left_mul, S.left_mul, S.left_mul_ne h₀, S.left_mul_ne h₀.symm,
      T.left, one_mul, add_zero, zero_add, S.left_one]

/-- The relative modular group of the perturbed vector with respect to a
third vector. -/
theorem chain (S : Slot E K) (r : Regular M Ω ζ) (r' : Regular M (A (Real.pi * I) Ω) ζ)
    (t : ℝ) (x : E) : S.part r' 0 1 t x = A t (S.part r 0 1 t x) := by
  let T₁ := T.lift S r
  let S₁ := slot K
  let a (t : ℂ) := S.left 0 0 (A t) + S.left 1 1 1
  have hξ : a (Real.pi * I) (S.pair Ω ζ) = S.pair (A (Real.pi * I) Ω) ζ := by
    change (S.left 0 0 (A (Real.pi * I)) + S.left 1 1 1) (S.pair Ω ζ) = _
    rw [add_apply, S.left_pair, S.left_pair, Slot.pair]
    rfl
  obtain ⟨w,hw,hc⟩ := S₁.exists_cocycle' T₁.regular t
  have hf (z : K) : S.flow r' t z = w (a t (S.flow r t z)) := by
    have h₁ := hc 0 z
    rw [T₁.flow_first S₁, S₁.part_zero T₁.regular] at h₁
    refine Eq.trans ?_ h₁
    have hsp : S.space r' = standard T₁.regular.first T₁.regular.first' := by
      refine StandardSubspace.ext ?_
      change localSpace (S.rows M) _ = localSpace (S.rows M) (a (Real.pi * I) (S.pair Ω ζ))
      rw [hξ]
    change motion (S.space r') t z = _
    rw [hsp]
  have ha₁ (y : E) : a t (S.put 1 1 y) = S.put 1 1 y := by
    change (S.left 0 0 (A t) + S.left 1 1 1) _ = _
    rw [add_apply, S.left_put, S.left_put, ite_eq_right zero_ne_one, ite_eq_left rfl, zero_add]
    rfl
  have ha₀ (y : E) : a t (S.put 0 1 y) = S.put 0 1 (A t y) := by
    change (S.left 0 0 (A t) + S.left 1 1 1) _ = _
    rw [add_apply, S.left_put, S.left_put, ite_eq_left rfl, ite_eq_right one_ne_zero, add_zero]
  have hζ : w (S.put 1 1 ζ) = S.put 1 1 ζ := by
    have h₁ := hf (S.put 1 1 ζ)
    rw [S.flow_put, S.flow_put, S.part_last r', S.part_last r,
      show motion (standard r.last r.last') t ζ = ζ from unitary_vacuum r.last r.last' t, ha₁] at h₁
    exact h₁.symm
  have hall (y : E) : w (S.put 0 1 y) = S.put 0 1 y := by
    refine congrFun (r.last.equalizer (w.continuous.comp (S.put 0 1).continuous)
      (S.put 0 1).continuous (funext fun X => ?_)) y
    change w (S.put 0 1 (X.val ζ)) = S.put 0 1 (X.val ζ)
    have hl : S.left 0 1 X.val (S.put 1 1 ζ) = S.put 0 1 (X.val ζ) := by
      rw [S.left_put, ite_eq_left rfl]
    have hm := DFunLike.congr_fun (VonNeumannAlgebra.mem_commutant_iff.mp hw _
      (S.left_mem X.property 0 1)) (S.put 1 1 ζ)
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hζ, hl] at hm
    exact hm.symm
  have hz := hf (S.put 0 1 x)
  rw [S.flow_put, S.flow_put, ha₀, hall] at hz
  have hp := congrArg (ContinuousLinearMap.adjoint (S.put 0 1)) hz
  rwa [S.take_put, S.take_put, ite_eq_left ⟨rfl,rfl⟩, ite_eq_left ⟨rfl,rfl⟩] at hp

end Perturb.Twist
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
