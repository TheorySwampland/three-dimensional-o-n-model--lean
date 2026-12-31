module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Lift

/-! A bounded loss in the number of marks only changes the bound for an analytic quantity. No change of the geometric weight or of its trimming threshold is involved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set

variable {κ P : Type} [MeasurableSpace P] {F : Frame κ} {o : F.Tables} {t : Gain F o}
    {S : F.Quantity o P} {m n : P → ℕ} {E U : Set P}

theorem Lift.change (h : t.Lift S m E) (hm : Measurable m) (hn : Measurable n)
    (k : ℕ) (hk : ∀ p ∈ E, n p ≤ m p + k) :
    t.Lift S n E := by
  obtain ⟨X,hx,he⟩ := h
  let f (p : P) := min (t.a ^ n p / t.a ^ m p) (t.a ^ k)
  have hf : Measurable f :=
    (((measurable_from_nat (f := fun i => t.a^i)).comp hn).div
      ((measurable_from_nat (f := fun i => t.a^i)).comp hm)).min measurable_const
  have ha := zero_lt_one.trans_le t.one
  have hh (p : P) : ‖f p‖ ≤ t.a^k := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min
      (div_nonneg (pow_nonneg ha.le _) (pow_nonneg ha.le _)) (pow_nonneg ha.le k))]
    exact min_le_right _ _
  refine ⟨X.weigh (Symbol.constant f hf hh) rfl,hx,fun V p hp => ?_⟩
  have hl : t.a ^ n p / t.a ^ m p ≤ t.a ^ k := by
    rw [div_le_iff₀ (pow_pos ha _),← pow_add,add_comm k]
    exact pow_le_pow_right₀ t.one (hk p hp)
  change X.form _ p * f p = _
  rw [he V p hp,show f p = _ from min_eq_left hl,mul_comm,← mul_assoc,
    div_mul_cancel₀ _ (pow_ne_zero _ ha.ne')]

theorem Lift.lower (h : t.Lift S m E) (hm : Measurable m) (hn : Measurable n)
    (hk : ∀ p ∈ E, n p ≤ m p) : t.Lift S n E := h.change hm hn 0 hk

theorem Lift.rescale (h : t.Lift S m E) (c : Weight P) {f : P → ℝ} (hf : Measurable f)
    {K : ℝ} (hK : 0 ≤ K) (hu : ∀ p ∈ U, f p ≠ 0 → p ∈ E) :
    t.Lift (S.rescale c f hf hK) m U := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨X.rescale c f hf hK,rfl,fun V p hp => ?_⟩
  change Weight.trim X.weight c f K p * X.form _ p =
    _ * (Weight.trim S.weight c f K p * S.form V p)
  rw [hx]
  by_cases h : f p = 0
  · simp only [Weight.trim,h,ite_self,zero_mul,mul_zero]
  rw [he V p (hu p hp h),mul_left_comm]

theorem Lift.scale (h : t.Lift S m E) (c : Weight P) {f : P → ℝ} (hf : Measurable f) :
    t.Lift (F.scale S c f hf) m E := h.rescale c hf _ (fun _ hp _ => hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
