module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Group
import Mathlib.Tactic.Linarith

/-! Transfer an error budget across a panel restriction and a flat centered correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Reference Residual
open Meet (PositiveScale)
open Reverse (Row lift normAt normAt_nonneg normAt_mono)
open Actual.Update.Dual (Priced)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {y : ℕ → ℝ} {q : Time → Letters A}
    {S : ℕ → ℕ} {F G : ∀ s : Time, Reverse.Row A (S s.1)}
open Actual.Update.Power (Pair)

variable {S' : ℕ → ℕ} {r : Time → Letters A} {j k k' a b : ℕ}
    {V : ∀ i : Time, Pair A (S i.1)} {W : ∀ i : Time, Pair A (S' i.1)}
    {B : ℝ} {E : ∀ i : Time, Reverse.Row A (S' i.1)}

theorem deduct (hy : PositiveScale l y) (hs : ∀ i, S' i ≤ S i) (hj : 0 < j)
    (hv : Budget (I := Time) (A := A) (slice l y B) (fun i => y i.1) r q
      (S := fun i => S i.1) V j k)
    (he : ∀ᶠ i in slice l y B, Update.Dual.Priced (q i) k' b (y i.1^j) (E i))
    (ht : ∀ᶠ i in slice l y B, (W i).1 = (V i).1 ∧ E i 1 = 0 ∧
      (W i).2 = (V i).2.comp (lift (hs i.1)) + E i) :
    Budget (I := Time) (A := A) (slice l y B) (fun i => y i.1) r q
      (S := fun i => S' i.1) W (j-1) (max k k') := by
  obtain ⟨a,hv⟩ := hv
  refine ⟨max a b,fun K hK => ?_⟩
  obtain ⟨d,hd,hv⟩ := hv K hK
  have hz := scale_slice hy B
  refine ⟨d,hd,?_⟩
  filter_upwards [hv,he,ht,hz.pos,absorb_nat hz (show j-1 < j by omega) 2]
    with i h₁ h₂ ⟨h₃,h₄,h₅⟩ h₆ h₇
  have hb := pow_nonneg h₆.le j
  have hv := restricted h₁.row (hs i.1)
  constructor
  · rw [h₃]
    exact h₁.field.mono le_rfl le_rfl (by linarith only [hb,h₇])
  · rw [h₅]
    refine ⟨by rw [LinearMap.add_apply,hv.zero,h₄,zero_add],?_⟩
    exact joint (raise hv.bound hb (le_max_left ..) (le_max_left ..))
      (raise h₂ hb (le_max_right ..) (le_max_right ..)) h₇

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
