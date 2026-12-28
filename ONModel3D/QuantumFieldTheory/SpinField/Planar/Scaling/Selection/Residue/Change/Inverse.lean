module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series.Bound
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Invert the moving magnetic change of coordinates. The inverse is
an actual formal multilinear series, bounded degree by degree on the
filter where the linear part has a uniform lower bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Asymptotics Meet FormalMultilinearSeries
open scoped Topology

variable {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter ι} {φ : Family ι X E}

theorem bounded_rightInv (hφ : BoundedCoeff l φ) {J : ι → X ≃L[ℝ] E}
    (hJ : (fun s => (J s).symm.toContinuousLinearMap) =O[l] fun _ => (1:ℝ)) :
    BoundedCoeff l (fun s => (φ s).rightInv (J s) 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    match i with
    | 0 =>
      simp only [rightInv_coeff_zero]
      exact isBigO_const_const _ one_ne_zero _
    | 1 =>
      refine (isBigO_of_le _ fun s => ?_).trans hJ
      change ‖(φ s).rightInv (J s) 0 1‖ ≤ _
      rw [rightInv_coeff_one, LinearIsometryEquiv.norm_map]
    | i+2 =>
      let q : Family ι E X := fun s j => if j < i+2 then (φ s).rightInv (J s) 0 j else 0
      have hq : BoundedCoeff l q := by
        intro j
        by_cases hj : j < i+2
        · simpa only [q, hj, ite_true] using ih j hj
        simp only [q, ite_eq_right hj]
        exact isBigO_const_const _ one_ne_zero _
      have ht := hJ.norm_left.mul ((bounded_comp hq hφ) (i+2)).norm_left
      simp only [one_mul] at ht
      refine (IsBigO.of_norm_le fun s => ?_).trans ht
      change ‖(φ s).rightInv (J s) 0 (i+2)‖ ≤ _
      rw [rightInv, norm_neg]
      exact ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _

structure Reversion (l : Filter ι) (φ : Family ι X E) (ψ : Family ι E X) : Prop where
  forward : BoundedCoeff l φ
  backward : BoundedCoeff l ψ
  center : ∀ s, φ s 0 = 0
  origin : ∀ s, ψ s 0 = 0
  left : ∀ᶠ s in l, (ψ s).comp (φ s) = FormalMultilinearSeries.id ℝ X 0
  right : ∀ᶠ s in l, (φ s).comp (ψ s) = FormalMultilinearSeries.id ℝ E 0

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]

theorem exists_reversion (hφ : BoundedCoeff l φ) (h₀ : ∀ s, φ s 0 = 0)
    (h : LowerBound l φ) (hdim : Module.finrank ℝ X = Module.finrank ℝ E) :
    ∃ ψ, Reversion l φ ψ := by
  classical
  obtain ⟨C, hc, he⟩ := h
  have hL (s : ι) (hs : ∀ x, ‖x‖ ≤ C * ‖φ s 1 (fun _ => x)‖) :
      ∃ J : X ≃L[ℝ] E, ‖J.symm.toContinuousLinearMap‖ ≤ C ∧
        φ s 1 = (continuousMultilinearCurryFin1 ℝ X E).symm J := by
    let L := continuousMultilinearCurryFin1 ℝ X E (φ s 1)
    have hinj : Function.Injective L.toLinearMap := by
      intro x y hxy
      change L x = L y at hxy
      have hm : ‖x-y‖ ≤ C * ‖L (x-y)‖ := hs _
      rwa [map_sub, hxy, sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hm
    let J := (L.toLinearMap.linearEquivOfInjective hinj hdim).toContinuousLinearEquiv
    refine ⟨J, J.symm.toContinuousLinearMap.opNorm_le_bound hc.le ?_, ?_⟩
    · intro y
      have hu : ‖J.symm y‖ ≤ C * ‖J (J.symm y)‖ := hs _
      rwa [J.apply_symm_apply] at hu
    exact ((continuousMultilinearCurryFin1 ℝ X E).symm_apply_apply _).symm
  have : Nonempty (X ≃L[ℝ] E) := ⟨ContinuousLinearEquiv.ofFinrankEq hdim⟩
  choose! J hJ using hL
  have hb : (fun s => (J s).symm.toContinuousLinearMap) =O[l] fun _ => (1:ℝ) := by
    refine IsBigO.of_bound C ?_
    filter_upwards [he] with s hs
    simpa only [norm_one, mul_one] using (hJ s hs).1
  refine ⟨fun s => (φ s).rightInv (J s) 0, hφ, bounded_rightInv hφ hb, h₀, ?_, ?_, ?_⟩
  · intro s
    ext
    simp
  · filter_upwards [he] with s hs
    rw [← leftInv_eq_rightInv _ _ _ (hJ s hs).2, leftInv_comp _ _ _ (hJ s hs).2]
  filter_upwards [he] with s hs
  rw [comp_rightInv _ _ _ (hJ s hs).2, h₀]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
end
