module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Approx
import Mathlib.Tactic.Positivity

/-! Passing through the diagonal posterior loses no moment. A strict change of degree
can use the larger budget and the wider output box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial

open Finset Reference Real
open Reverse (Test normAt lift normAt_mono normAt_lift normAt_nonneg)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n m N r R k j a P : ℕ} {p q : Letters A}
    {B C D E H c : ℝ} {f g : Test A N}

def Respects (U : Rule A) (hn : n ≤ N) : Prop :=
  ∀ f : Test A N, ∀ g : Test A n,
    U N N ⟨le_rfl⟩ (f - lift hn g) = U N N ⟨le_rfl⟩ f - U n N ⟨hn⟩ g

structure Move (U : Rule A) (p q : Letters A) (hn : n ≤ m) (hm : m ≤ N)
    (R r k j : ℕ) (B C : ℝ) : Prop where
  linear : Respects U (hn.trans hm)
  inside : ∀ f, normAt q k (U n m ⟨hn⟩ f) ≤ B * normAt p R f
  outside : ∀ f, normAt q j (U N N ⟨le_rfl⟩ f) ≤ B * normAt p r f
  tail : ∀ f, normAt q j (restrict A U hn hm f) ≤ C * normAt p R f

variable {U : Rule A} {hn : n ≤ m} {hm : m ≤ N}

theorem Move.apply (h : Move U p q hn hm R r k j B C) (hj : 0 < j)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hf : Approx p (hn.trans hm) R r D E f) :
    Approx q hm k j (B*D) (B*E+C*D) (U N N ⟨le_rfl⟩ f) := by
  obtain ⟨g,hg,he⟩ := hf
  refine ⟨U n m ⟨hn⟩ g,(h.inside g).trans (mul_le_mul_of_nonneg_left hg hB),?_⟩
  have hd := Paid.norm_add q hj (U N N ⟨le_rfl⟩ (f-lift (hn.trans hm) g)) (restrict A U hn hm g)
  refine le_trans ?_ (add_le_add
    ((h.outside (f - lift (hn.trans hm) g)).trans (mul_le_mul_of_nonneg_left he hB))
    ((h.tail g).trans (mul_le_mul_of_nonneg_left hg hC)))
  simpa only [h.linear f g,Word.Fold.Potential.Posterior.restrict,sub_add_sub_cancel] using hd

theorem paid_move (h : Paid p q k R a P c B U) (hB : 0 ≤ B)
    (hj : j ≤ k) (hP : P*(1+n) ≤ m) (hl : Respects U (hn.trans hm)) :
    Move U p q hn hm R R k j (B*(1+N)^a) (B*exp (-(c*m))) := by
  refine ⟨hl,fun f => (h.size hn f).trans ?_,fun f =>
    (normAt_mono _ hj _).trans (h.size le_rfl f),fun f =>
    (normAt_mono _ hj _).trans (h.tail hn hm hP f)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Nat.cast_le.mpr (hn.trans hm))) _) hB)
      (normAt_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Spatial
end
