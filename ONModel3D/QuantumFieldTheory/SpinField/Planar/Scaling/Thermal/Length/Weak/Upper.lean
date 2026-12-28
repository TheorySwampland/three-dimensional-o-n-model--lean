module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Remote

/-! A uniform same-temperature upper bound on the ordinary kernel
after identifying any distant set. Its additive error is one power
of the density at the separation radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Ring.Patch (oneRoot)

theorem remote_upper (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ β, ∀ hb : β ∈ Set.Ioc 0 betaChi, ∀ s : ℕ, 1 ≤ s →
      ∀ N : ℕ, ∀ S : Finset ↥(box N), ∀ q : Option ↥(box N) → ℝ, q ≤ 1 →
      ∀ i j : ↥(box N),
        (∀ x ∈ S, (s:ℝ) ≤ 4 * ‖x.val-i.val‖) →
        (∀ x ∈ S, (s:ℝ) ≤ 4 * ‖x.val-j.val‖) →
        response (Ring.identify (freeGraph hb.1.le (box N)) (oneRoot S)) q (some i) (some j) ≤
          spinTwoPoint (XY.freeState β) (j.val-i.val) + C * (X β s / (s:ℝ)^3) := by
  obtain ⟨H,hH,h⟩ := remote_of_boundedTwist ht
  refine ⟨H^2,one_le_pow₀ hH,fun β hb s hs N S q hq i j hi hj => ?_⟩
  have h₀ : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ha (y : ↥(box N)) (hy : ∀ x ∈ S, (s:ℝ) ≤ 4 * ‖x.val-y.val‖) : y ∉ S := by
    intro he
    have hy' := hy y he
    rw [sub_self,norm_zero,mul_zero] at hy'
    exact h₀.not_ge hy'
  refine (response_mono _ hq _ _).trans
    ((oneRoot_bound _ S i j (ha i hi) (ha j hj)).trans
      (add_le_add (Arrival.response_le hb.1.le le_rfl i j) ?_))
  refine (mul_le_mul (h β hb s hs N j S hj) (h β hb s hs N i S hi) (fixed_nonneg ..)
    (mul_nonneg (one_pos.trans_le hH).le (level_pos hb hs).le)).trans_eq ?_
  rw [← sq,mul_pow,level_sq hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
