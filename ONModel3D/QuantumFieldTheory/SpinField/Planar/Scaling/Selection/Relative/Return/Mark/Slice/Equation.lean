module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Expansion

/-! On the first possibly nonzero gradient, the transfer is its real
part. This uses stability of the kernel at every operator coefficient.
A test is always read after imposing the stationary equations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice

open Module MvPowerSeries Reference.Action Reference.Action.Series Finset IsLocalRing

variable {ι B : Type} [Fintype ι] [DecidableEq ι] [CommRing B] [Algebra ℝ B]
    {E V : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] B) {M : ℕ}
    (ht : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)
    {T : Module.End (MvPowerSeries ι ℝ) (Series ι E)} {P : Module.End ℝ E}
    {δ : E →ₗ[ℝ] V} {L : Dual ℝ B} {x y : Series ι E}

include ht in
omit [DecidableEq ι] in
theorem read_equal (L : Dual ℝ B)
    (h : ∀ g : Dual ℝ V, φ (evaluate (g.comp δ) x) = φ (evaluate (g.comp δ) y)) :
    δ (read φ M L x) = δ (read φ M L y) := by
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro g
  rw [map_sub,← LinearMap.comp_apply,← LinearMap.comp_apply,dual φ ht,dual φ ht,h,sub_self]

include ht in
theorem transfer (ht₀ : ∀ v, term 0 (T v) = P (term 0 v))
    (hk : ∀ z, δ z = 0 → ∀ d, δ (Shift.piece T d z) = 0)
    (hx : ∀ f, constantCoeff f = 0 → δ (read φ M (move L (φ f)) x) = 0) :
    δ (read φ M L (T x)) = δ (P (read φ M L x)) := by
  let R := T - linear P
  have h : δ (read φ M L (R x)) = 0 := by
    rw [convolution φ ht,map_sum]
    refine sum_eq_zero fun d _ => ?_
    let z := read φ M (move L (φ (monomial d 1))) x
    change δ (term d (T (embed z) - linear P (embed z))) = 0
    rw [map_sub,term_linear]
    by_cases hd : d = 0
    · rw [hd,ht₀,sub_self,map_zero]
    have hz : δ z = 0 := hx _ (by
      rw [← coeff_zero_eq_constantCoeff_apply,coeff_monomial_ne (Ne.symm hd)])
    have he : δ (term d (T (embed z))) = 0 := hk z hz d
    rw [map_sub,he,term_embed,ite_eq_right hd,map_zero,map_zero,sub_zero]
  rw [show R x = T x - linear P x from rfl,read_sub,read_linear,map_sub,sub_eq_zero] at h
  exact h

include ht in
theorem equation (ht₀ : ∀ v, term 0 (T v) = P (term 0 v))
    (hk : ∀ z, δ z = 0 → ∀ d, δ (Shift.piece T d z) = 0)
    {u w : ι → Series ι E} {b c : ι → MvPowerSeries ι ℝ}
    (hx : ∀ f, constantCoeff f = 0 → δ (read φ M (move L (φ f)) x) = 0)
    (hu : ∀ i f, constantCoeff f = 0 → δ (read φ M (move L (φ f)) (u i)) = 0)
    (hb : ∀ i f, constantCoeff f = 0 → move L (φ f) (φ (b i)) = 0)
    (hc : ∀ i, constantCoeff (c i) = 0)
    (he : ∀ g : Dual ℝ V, φ (evaluate (g.comp δ) (T x)) =
      φ (evaluate (g.comp δ) (x + (∑ i, c i • u i) + ∑ i, b i • w i))) :
    δ (P (read φ M L x) - read φ M L x) = δ (∑ i, L (φ (b i)) • term 0 (w i)) := by
  have ha : δ (read φ M L (∑ i, c i • u i)) = 0 := by
    rw [read_sum,map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [read_smul φ ht,hu i _ (hc i)]
  have hw : read φ M L (∑ i, b i • w i) = ∑ i, L (φ (b i)) • term 0 (w i) := by
    rw [read_sum]
    exact sum_congr rfl fun i _ => leading φ ht L (b i) (w i) (hb i)
  have h := read_equal φ ht L he
  rw [transfer φ ht ht₀ hk hx,read_add,read_add,hw,map_add,map_add,ha,add_zero] at h
  rw [map_sub,h,add_sub_cancel_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark.Slice
end
