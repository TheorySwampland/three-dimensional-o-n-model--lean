module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Source.Field
import Mathlib.Tactic.Positivity

/-! A reduced physical table can be absorbed into the graph before
turning on the field, since all pinned sites retain unit radius.
Only the initial square root at the remote root must be canceled. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion

open NonGaussian.Bridge NonGaussian.Bridge.Chain.Signed
open Thermal.Length Thermal.Length.Weak
open Thermal.Ring.Patch (field magnet)
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {S : Finset I} {t : ℝ}

omit [Fintype I] [Fintype E] in
theorem ghost_env (hs : ∀ x ∈ S, q x = 1) (ht : 0 ≤ t) :
    environment (ghost g S ht) (Source.table q 1) = ghost (environment g q) S ht := by
  have he : (ghost g S ht).weaken (Source.table q 1) =
      (ghost (environment g q) S ht).coupling := by
    funext e
    cases e with
    | inl e => rfl
    | inr i =>
      change field S t i * Real.sqrt (q i) * Real.sqrt 1 = field S t i
      by_cases hi : i ∈ S
      · simp [hs i hi]
      simp [field,hi]
  unfold environment
  congr 1

variable {g} {x : I} {A B : I → Prop} {u Z : ℝ}

theorem field_env (h : Source.Field g q x S A B u (Real.sqrt (q x) * Z))
    (hq : 0 ≤ q) (hx : 0 < q x) (hs : ∀ i ∈ S, q i = 1)
    (hb : ∀ i, B i → q i = 1) (t : ℝ) (ht : 0 ≤ t)
    (f : ℝ) (hf : 0 < f) (hu : f ≤ u)
    (hm : ∀ i, B i → magnet (environment g q) i S t ≤ f) :
    (reach (ghost (environment g q) S ht) 1 (some x) none (Source.physical A)).toReal *
      u^2 ≤ Z*f := by
  have he := h t ht 1 one_pos le_rfl f hf (by simpa only [Real.sqrt_one,mul_one] using hu)
  have hc : ∀ i, B i →
      response (ghost g S ht) (Source.table q 1) (some i) none ≤ f := by
    intro i hi
    rw [response_scale,ghost_env g hs]
    simp only [Source.table,hb i hi,Real.sqrt_one,one_mul]
    exact (response_ghost _ _ ht i).trans_le (hm _ hi)
  have hp := he hc
  rw [reach_scale _ (Source.table_nonneg hq zero_le_one),ghost_env g hs] at hp
  simp only [Source.table,Real.sqrt_one,mul_one,mul_assoc] at hp
  exact le_of_mul_le_mul_left hp (Real.sqrt_pos.mpr hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion
