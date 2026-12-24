module

public import ONModel3D.StatisticalMechanics.Stiffness.Continuity.Component
public import ONModel3D.StatisticalMechanics.Stiffness.Spin.Linear
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Divergence
public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Symbol

/-! The spectrum of one current in a reflection positive state is the contact
term minus the diagonal twist symbol. It is nonnegative, and the twist symbol
increases in the modulus of every momentum transverse to the bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity

open MeasureTheory ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState Normal)
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N} {F : Momentum → ℂ}

theorem current_local (i : Fin 3) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    IsLocalL2 ν.toMeasure {0,Pi.single i 1} (current (N := N) β T i 0) :=
  ⟨(Ward.continuous_current i 0).measurable,
    (Ward.continuous_current i 0).memLp_of_hasCompactSupport (.of_compactSpace _),
    fun σ τ h => by
      unfold current
      rw [h 0 (.inl rfl),h (0 + Pi.single i 1) (.inr (zero_add _))]⟩

theorem current_translate (i : Fin 3) (x : Site) :
    current (N := N) β T i 0 ∘ QFTInfra.LatticeMaximalCorrelation.translate x =
      current β T i x := by
  funext σ
  simp only [current,Function.comp_apply,QFTInfra.LatticeMaximalCorrelation.translate,add_zero,
    zero_add]

/-- The reflection that exchanges the endpoints of a bond reverses its current. -/
theorem current_mean (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    (i : Fin 3) (x : Site) : (∫ σ, current β T i x σ ∂ν.toMeasure) = 0 := by
  have h0 : (∫ σ, current β T i 0 σ ∂ν.toMeasure) = 0 := by
    have hm := (Normal.axis i).mirror_preserving hr 1
    have h := integral_map hm.aemeasurable
      (Ward.continuous_current (N := N) (β := β) (T := T) i 0).aestronglyMeasurable
    rw [hm.map_eq] at h
    have h1 : (Normal.axis i).mirror 1 0 = Pi.single i 1 := by simp [Normal.mirror]
    have h2 : (Normal.axis i).mirror 1 (Pi.single i 1) = 0 := by
      simp [Normal.mirror]
    have he (σ : SpinConfiguration N) :
        current β T i 0 (σ ∘ (Normal.axis i).mirror 1) = -current β T i 0 σ := by
      simp only [current,Function.comp_apply,zero_add,h1,h2]
      rw [Ward.skew_inner hT,real_inner_comm,mul_neg]
    simp only [he,integral_neg] at h
    linarith
  rw [← current_translate,← h0]
  exact Ward.integral_shift hr.stationary x (Ward.continuous_current i 0)

theorem current_autocov (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T)
    (i : Fin 3) :
    autocov ν.toMeasure (current β T i 0) = Ward.pairing β ν T T i i := by
  funext x
  unfold autocov covariance Ward.pairing
  rw [current_translate,current_mean hr hT,current_mean hr hT]
  simp only [sub_zero]

theorem symbol_delta : HasSymbol (fun x => if x = 0 then 1 else 0) 0 (fun _ => 1) := by
  refine ⟨Ward.reads_delta.integrable,continuousOn_const,fun x => ?_⟩
  have hp : (2 * (Real.pi : ℂ)) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [eq_div_iff hp,mul_comm]
  refine (Ward.reads_delta.value x).symm.trans ?_
  simp only [Ward.wave,Pi.zero_apply,add_zero]
  rfl

/-- The current spectrum in terms of the twist symbol. -/
theorem pairing_symbol {i : Fin 3} (h : HasSymbol (twist β ν T T i i) 0 F) :
    HasSymbol (Ward.pairing β ν T T i i) 0 (fun k => (Ward.contact β ν T T i : ℂ) - F k) := by
  have hs := (symbol_delta.const_mul (Ward.contact β ν T T i)).add (h.const_mul (-1))
  convert hs using 1
  · funext x
    rw [Ward.twist_eq]
    simp only [true_and,add_self_div_two]
    split_ifs <;> ring
  · funext k
    push_cast
    ring

variable (hr : IsReflectionPositiveState ν.toMeasure) (hT : T.adjoint = -T) {i : Fin 3}
  (hF : HasSymbol (twist β ν T T i i) 0 F)
include hr hT hF

theorem twist_axis {j l : Fin 3} (hji : j ≠ i) (hjl : j ≠ l) (hil : i ≠ l) {k k' : Momentum}
    (hk : k ∈ interior zone) (hk0 : k ≠ 0) (hk' : k' ∈ interior zone) (hk0' : k' ≠ 0)
    (hi : k' i = k i) (hl : k' l = k l) (hj : |k j| ≤ |k' j|) :
    (F k).re ≤ Ward.contact β ν T T i ∧ (F k).re ≤ (F k').re := by
  have hs := pairing_symbol hF
  rw [← current_autocov hr hT] at hs
  have h := axis_compare hji hjl hil hr ((Set.finite_singleton _).insert _) (current_local i ν) hs
    (fun y hy => by
      rcases hy with rfl | rfl
      · rfl
      · exact Pi.single_eq_of_ne hji 1) hk hk0 hk' hk0' hi hl hj
  simp only [Complex.sub_re,Complex.ofReal_re] at h
  exact ⟨by linarith [h.1],by linarith [h.2.1]⟩

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Continuity
end
