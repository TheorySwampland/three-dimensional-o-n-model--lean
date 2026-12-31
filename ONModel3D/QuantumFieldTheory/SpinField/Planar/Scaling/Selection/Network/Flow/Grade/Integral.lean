module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Tally

/-! The extra power passes through integration when the exponent is independent of the integration variable. Agreement on the support of the kernel suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain

open Set MeasureTheory
open scoped Classical

variable {κ P Y : Type} [MeasurableSpace P] [MeasurableSpace Y] {F : Frame κ}
    {o : F.Tables} {t : Gain F o} {S : F.Quantity o (P × Y)}
    {m : P → ℕ} {E : Set (P × Y)} {U : Set P}
    {g : P × Y → ℝ} {A : P → ℝ} {K : ℝ}

theorem Lift.integral (h : t.Lift S (fun p => m p.1) E) (μ : Measure Y) [SFinite μ]
    (c : Weight P) (hc : S.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) (hK : 0 ≤ K)
    (hi : ∀ p, Integrable (fun y => g (p,y)) μ) (hk : ∀ p, ∫ y, |g (p,y)| ∂μ ≤ K)
    (hu : ∀ p ∈ U, ∀ y, g (p,y) ≠ 0 → (p,y) ∈ E) :
    t.Lift (S.integral μ c hc g hg hK hi hk) m U := by
  obtain ⟨X,hx,he⟩ := h
  refine ⟨X.integral μ c (hx.trans hc) g hg hK hi hk,rfl,fun V p hp => ?_⟩
  change (∫ y, g (p,y) * X.form (boost t.a V) (p,y) ∂μ) =
    t.a^m p * ∫ y, g (p,y) * S.form V (p,y) ∂μ
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  dsimp only
  by_cases hy : g (p,y) = 0
  · rw [hy,zero_mul,zero_mul,mul_zero]
  rw [he V (p,y) (hu p hp y hy),mul_left_comm]

theorem Lift.average (h : t.Lift S (fun p => m p.1) E) (μ : Measure Y) [SFinite μ]
    (c : Weight P) (hc : S.weight = c.pull Prod.fst measurable_fst)
    (hg : Measurable g) (hA : Measurable A) (hA' : ∀ p, 0 < A p) (hK : 0 ≤ K)
    (hu : ∀ p ∈ U, ∀ y, g (p,y) ≠ 0 → (p,y) ∈ E) :
    t.Lift (S.average μ c hc hg hA hA' hK) m U := by
  unfold Symbol.average
  refine Lift.rescale (E := U) (h.integral μ c hc _ _ _ _ ?_) _ _ _ (fun _ hp _ => hp)
  intro p hp y hy
  refine hu p hp y fun he => hy ?_
  simp only [fairKernel,he,zero_div,ite_self]

theorem Lift.tally {X : F.Quantity o (P × ℕ)}
    (h : t.Lift X (fun p => m p.1)) (c : Weight P)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) :
    t.Lift (F.tally X c G hG) m := by
  unfold Frame.tally
  exact ((h.scale _ _).weigh _ _).integral _ _ _ _ _ _ _ (fun _ _ _ _ => trivial)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Gain
end
