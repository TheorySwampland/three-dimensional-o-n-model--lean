module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Split
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Diagonal readings may be redundant. Restricting to their attained
range yields a strictly contracting backward step and a joint section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin

open Filter Meet.Green Meet.Resolvent
open scoped Topology

variable {H X ι : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype ι]
    {T : H →L[ℝ] H} {P : H →L[ℝ] X} {I : X →L[ℝ] H} {t : ℝ}
    {q : H →L[ℝ] ι → ℝ} {a : ι → ℝ}

theorem inverse_rate (ha : ∀ i, 1 < a i) :
    ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ i, (a i)⁻¹ < r := by
  have he : ∀ᶠ r : ℝ in 𝓝[<] 1, ∀ i, (a i)⁻¹ < r :=
    eventually_all.mpr fun i =>
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds (inv_lt_one_of_one_lt₀ (ha i)))
  have hr : ∀ᶠ r : ℝ in 𝓝[<] 1, r ∈ Set.Ioo (0 : ℝ) 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin
  exact (hr.and he).exists

theorem retreat (ha : ∀ i, 1 < a i) (hq : ∀ z i, q (T z) i = a i * q z i)
    {J : q.range →L[ℝ] H} (hj : ∀ u, q.rangeRestrict (J u) = u) :
    ∃ A : q.range →L[ℝ] q.range, Function.Injective A ∧ ‖A‖ < 1 ∧
      ∀ z, A (q.rangeRestrict (T z)) = q.rangeRestrict z := by
  let B := q.rangeRestrict.comp (T.comp J)
  have hp (i) := zero_lt_one.trans (ha i)
  have hB (u : q.range) (i : ι) : (B u).val i = a i * u.val i := by
    have he : q (J u) = u.val := congrArg Subtype.val (hj u)
    exact (hq (J u) i).trans (by rw [he])
  have hi : Function.Injective B.toLinearMap := by
    intro u v h
    refine Subtype.ext (funext fun i => mul_left_cancel₀ (hp i).ne' ?_)
    rw [← hB,← hB,show B u = B v from h]
  let e := (B.toLinearMap.linearEquivOfInjective hi rfl).toContinuousLinearEquiv
  refine ⟨e.symm.toContinuousLinearMap,e.symm.injective,?_,fun z => ?_⟩
  · obtain ⟨r,⟨hr,hr'⟩,hu⟩ := inverse_rate ha
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hr.le fun u => ?_) hr'
    change ‖(e.symm u).val‖ ≤ r * ‖u‖
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hr.le (norm_nonneg _))).mpr fun i => ?_
    have he : u.val i = a i * (e.symm u).val i := by
      rw [← hB,show B (e.symm u) = u from e.apply_symm_apply u]
    have hf : (e.symm u).val i = (a i)⁻¹ * u.val i := by
      rw [he]
      rw [inv_mul_cancel_left₀ (hp i).ne']
    rw [hf,norm_mul,Real.norm_of_nonneg (inv_pos.mpr (hp i)).le]
    exact mul_le_mul (hu i).le (norm_le_pi_norm _ i) (norm_nonneg _) hr.le
  · apply e.injective
    change e (e.symm _) = B _
    rw [e.apply_symm_apply]
    exact Subtype.ext (funext fun i => (hq z i).trans (hB (q.rangeRestrict z) i).symm)

/-- A neutral section and finitely many expanding readings suffice,
including when the expanding family is empty. -/
theorem readings [CompleteSpace H] (hc : ∀ z, P (T z) = P z)
    (hi : ∀ x, P (I x) = x) (hi' : ∀ x, q (I x) = 0)
    (ha : ∀ i, 1 < a i) (hq : ∀ z i, q (T z) i = a i * q z i)
    (ht : 0 ≤ t) (hs : t < 1)
    (h : ∀ z, P z = 0 → q z = 0 → ‖T z‖ ≤ t * ‖z‖) :
    ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∃ M : Mode T (ContinuousLinearMap.id ℝ H) P ρ K, Right M := by
  obtain ⟨L,hL⟩ := q.toLinearMap.rangeRestrict.exists_rightInverse_of_surjective
    q.toLinearMap.range_rangeRestrict
  let J : q.range →L[ℝ] H := L.toContinuousLinearMap
  have hj (u) : q.rangeRestrict (J u) = u := DFunLike.congr_fun hL u
  obtain ⟨A,hA,hb,hr⟩ := retreat ha hq hj
  have d : Bands T P q.rangeRestrict A t :=
    ⟨hc,hr,hA,hb,ht,hs,fun z hz hz' => h z hz (congrArg Subtype.val hz')⟩
  have hu (x) : q.rangeRestrict (I x) = 0 := Subtype.ext (hi' x)
  refine d.mode (I := I) (J := J - I.comp (P.comp J)) ⟨hi,hu,fun u => ?_,fun u => ?_⟩
  · change P (J u - I (P (J u))) = 0
    rw [map_sub,hi,sub_self]
  · change q.rangeRestrict (J u - I (P (J u))) = u
    rw [map_sub,hu,sub_zero,hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin
end
