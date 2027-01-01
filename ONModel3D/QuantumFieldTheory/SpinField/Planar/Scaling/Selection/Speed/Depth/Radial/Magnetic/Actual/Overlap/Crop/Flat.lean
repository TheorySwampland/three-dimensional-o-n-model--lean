module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Dual.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Uniformly small row prices at every power on logarithmic intervals. -/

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

def Flat (l : Filter ℕ) (y : ℕ → ℝ) (q : Time → Letters A)
    (S : ℕ → ℕ) (F : ∀ s : Time, Reverse.Row A (S s.1)) : Prop :=
  ∃ k ≥ (2:ℕ), ∀ B > (0:ℝ), ∀ j : ℕ, ∃ a : ℕ, ∀ᶠ s in slice l y B,
    Update.Dual.Priced (q s) k a (y s.1 ^ j) (F s)

theorem raise {p : Letters A} {k k' n a a' : ℕ} {W : Reverse.Row A n} {r : ℝ}
    (h : Update.Dual.Priced p k a r W) (hr : 0 ≤ r) (hk : k ≤ k') (ha : a ≤ a') :
    Update.Dual.Priced p k' a' r W := by
  intro i hi f
  refine (h i hi f).trans ?_
  have := normAt_nonneg p k f
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by simp) ha) hr) (normAt_mono p hk f) this (by positivity)

theorem joint {p : Letters A} {k n a : ℕ} {V W : Reverse.Row A n} {r u : ℝ}
    (hv : Update.Dual.Priced p k a r V) (hw : Update.Dual.Priced p k a r W) (hr : 2*r ≤ u) :
    Update.Dual.Priced p k a u (V + W) := by
  intro i hi f
  rw [LinearMap.add_apply]
  refine (abs_add_le ..).trans ((add_le_add (hv i hi f) (hw i hi f)).trans ?_)
  rw [← add_mul,← add_mul,← two_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (by positivity))
    (normAt_nonneg ..)

theorem Flat.add (hf : Flat l y q S F) (hg : Flat l y q S G) (hy : PositiveScale l y) :
    Flat l y q S (fun s => F s + G s) := by
  obtain ⟨k,hk,hf⟩ := hf
  obtain ⟨k',_,hg⟩ := hg
  refine ⟨max k k',hk.trans (le_max_left ..),fun B hB j => ?_⟩
  obtain ⟨a,hf⟩ := hf B hB (j+1)
  obtain ⟨b,hg⟩ := hg B hB (j+1)
  have hz := scale_slice hy B
  refine ⟨max a b,?_⟩
  filter_upwards [hf,hg,hz.pos,absorb_nat hz (Nat.lt_succ_self j) 2] with s hr ht hp hu
  exact joint (raise hr (pow_nonneg hp.le _) (le_max_left ..) (le_max_left ..))
    (raise ht (pow_nonneg hp.le _) (le_max_right ..) (le_max_right ..)) hu

theorem Flat.neg (hf : Flat l y q S F) : Flat l y q S (fun s => -F s) := by
  obtain ⟨k,hk,hf⟩ := hf
  refine ⟨k,hk,fun B hB j => ?_⟩
  obtain ⟨a,hf⟩ := hf B hB j
  refine ⟨a,hf.mono fun s hs i hi f => ?_⟩
  rw [LinearMap.neg_apply,abs_neg]
  exact hs i hi f

theorem Flat.zero (hy : PositiveScale l y) : Flat l y q S (fun _ => 0) := by
  refine ⟨2,le_rfl,fun B _ j => ⟨0,?_⟩⟩
  filter_upwards [(scale_slice hy B).pos] with s hs i hi f
  rw [LinearMap.zero_apply,abs_zero]
  exact mul_nonneg (by positivity) (normAt_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
