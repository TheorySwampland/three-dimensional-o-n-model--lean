module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Source
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Keep the price of the dual norm independent of the field
moment. Fixed constants are absorbed by a single unused power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Finset Reference
open Meet (PositiveScale window)
open Meet.Green (discount discount_pos)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Update.Power (Pair)
open scoped Classical

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {f : Filter I} {z : I → ℝ} {p q : I → Letters A} {S : I → ℕ}
    {n k j : ℕ} {V W : ∀ i, Pair A (S i)}

def Budget (f : Filter I) (z : I → ℝ) (p q : I → Letters A)
    (V : ∀ i, Pair A (S i)) (n k : ℕ) : Prop :=
  ∃ a : ℕ, ∀ K : ℕ, 2 ≤ K → ∃ d > (0:ℝ), ∀ᶠ i in f,
    Update.Power.Bound (p i) (q i) K k a d (z i^n) (V i)

theorem absorb_nat (hz : PositiveScale f z) (h : n < j) (C : ℝ) :
    ∀ᶠ i in f, C*z i^j ≤ z i^n := by
  simpa only [Real.rpow_natCast] using absorb hz (Nat.cast_lt.mpr h) C

theorem Budget.lower (h : Budget f z p q V n k) (hz : PositiveScale f z)
    {k' n' : ℕ} (hn : n' ≤ n) (hk : k ≤ k') : Budget f z p q V n' k' := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := h K hK
  refine ⟨d,hd,?_⟩
  filter_upwards [h,hz.pos,hz.zero.eventually_le_const one_pos] with i hi hp hu
  exact hi.mono le_rfl hk le_rfl le_rfl (pow_le_pow_of_le_one hp.le hu hn)

theorem Budget.row (h : Budget f z p q V n k) :
    ∃ a : ℕ, ∀ᶠ i in f, Reverse.Cost (q i) k a (z i^n) (V i).2 := by
  obtain ⟨a,h⟩ := h
  obtain ⟨_,_,h⟩ := h 2 le_rfl
  exact ⟨a,h.mono fun _ hi => hi.row⟩

theorem Budget.field (h : Budget f z p q V n k) (K : ℕ) (hK : 2 ≤ K) :
    ∃ d > (0:ℝ), ∀ᶠ i in f, Decays (p i) K d (z i^n) (V i).1 := by
  obtain ⟨_,h⟩ := h
  obtain ⟨d,hd,h⟩ := h K hK
  exact ⟨d,hd,h.mono fun _ hi => hi.field⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
