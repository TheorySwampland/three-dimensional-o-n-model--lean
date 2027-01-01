module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Fine
import Mathlib.Tactic.Positivity

/-! Local input constraints are measured on a centered test;
only its placement in the outer panel carries a displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Reference
open Real (exp)
open Reverse (Row Test normAt normAt_mono normAt_nonneg lift)
open Translate (place)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {k j i t u n B H L N o : ℕ} {q : Letters A} {F G : Row A N} {C D a T δ : ℝ}

structure Input (q : Letters A) (k t u : ℕ) (a T : ℝ) (f : Test A n) : Prop where
  positive : 0 < a
  small : a ≤ 1
  amplitude : 0 ≤ T
  high : normAt q k f ≤ T
  low : normAt q 1 f ≤ a^(t+u)*T

theorem Input.scale {f : Test A n} (h : Input q k t u a T f) :
    0 ≤ a^t*T := mul_nonneg (pow_nonneg h.positive.le _) h.amplitude

theorem Input.mono {f : Test A n} (h : Input q k t u a T f)
    (hj : j ≤ k) (hi : i ≤ u) : Input q j t i a T f :=
  ⟨h.positive,h.small,h.amplitude,(normAt_mono _ hj _).trans h.high,
    h.low.trans (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h.positive.le h.small
      (Nat.add_le_add_left hi _)) h.amplitude)⟩

theorem Input.placed {f : Test A n} {v : Site} (h : Input q k t u a T f)
    (hq : ∀ S x, 0 < entries q S x) (hh : Homogeneous q) (hk : 0 < k)
    (hv : τ v (box n) ⊆ box N) : Input q k t u a T (place hv f) := by
  refine ⟨h.positive,h.small,h.amplitude,?_,?_⟩
  · rw [Translate.norm_place hq hh hk]
    exact h.high
  rw [Translate.norm_place hq hh one_pos]
  exact h.low

def Local (q : Letters A) (k t u B L : ℕ) (C : ℝ) (F : Row A N) : Prop :=
  ∀ n ≤ room B L, ∀ v ∈ box (spread B L), ∀ (h : τ v (box n) ⊆ box N)
    (f : Test A n) {a T : ℝ}, gain (-(B:ℝ)) L ≤ a → Input q k t u a T f →
      |F (place h f)| ≤ C*(a^t*T)

def Near (B L o i : ℕ) : Prop := i ≤ o+B*L ∧ o ≤ i+B*L

theorem Near.mono (h : Near B L o i) (hle : B ≤ H) : Near H L o i := by
  have := Nat.mul_le_mul_right L hle
  unfold Near at *
  omega

theorem Near.next (h : Near B L o i) (hl : 1 ≤ L) : Near (B+1) L o (i+1) := by
  unfold Near at *
  rw [add_mul,one_mul]
  omega

namespace Local

theorem mono (h : Local q k t u H L C F)
    (hk : k ≤ j) (hu : u ≤ i) (hb : B ≤ H) (hc : C ≤ D) : Local q j t i B L D F := by
  intro n hn v hv hs f a T he hf
  have ha := (gain_mono (neg_le_neg (Nat.cast_le.mpr hb)) L).trans he
  exact (h n (hn.trans (room_mono hb _)) v (Critical.Cut.box_subset (spread_mono hb _) hv)
    hs f ha (hf.mono hk hu)).trans (mul_le_mul_of_nonneg_right hc hf.scale)

theorem add (h : Local q k t u B L C F) (g : Local q k t u B L D G) :
    Local q k t u B L (C+D) (F+G) := by
  intro n hn v hv hs f a T he hf
  rw [LinearMap.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h _ hn v hv hs f he hf) (g _ hn v hv hs f he hf))

theorem scale (h : Local q k t u B L C F) (c : ℝ) :
    Local q k t u B L (|c| * C) (c • F) := by
  intro n hn v hv hs f a T he hf
  rw [LinearMap.smul_apply,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h _ hn v hv hs f he hf) (abs_nonneg c)

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
