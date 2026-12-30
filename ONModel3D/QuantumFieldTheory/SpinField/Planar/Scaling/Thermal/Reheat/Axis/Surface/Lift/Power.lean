module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Gram
import Mathlib.Tactic.Ring

/-! The powers of a symmetric heat sandwich place one copy of the
bounded reading at each odd multiple of the heat interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical MeasureTheory
open Equator.Rigid.Special.Axis
open Selection.Letter.Packet.Field.Annulus (move move_add move_zero moveEquiv)
open scoped InnerProductSpace ComplexConjugate

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Probe.Traces hm} {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}

def middle (T : Probe.Traces hm) (b : Cut) (s : ℝ) (n : ℕ) (w : Field 2) : ℝ :=
  ∏ j ∈ Finset.range n, (T.observation b.letter b.pos).value
    (move (Pi.single 0 (s + 2*s*(j:ℝ))) w)

theorem middle_succ (T : Probe.Traces hm) (b : Cut) (s : ℝ) (n : ℕ) (w : Field 2) :
    middle T b s (n+1) w =
      (T.observation b.letter b.pos).value (move (Pi.single 0 s) w) *
      middle T b s n (move (Pi.single 0 (s+s)) w) := by
  unfold middle
  rw [Finset.prod_range_succ',mul_comm]
  simp only [Nat.cast_zero,Nat.cast_succ,mul_zero,add_zero,move_add,← Pi.single_add]
  have he (j : ℕ) : s + 2*s*((j:ℝ)+1) = s + 2*s*(j:ℝ) + (s+s) := by ring
  simp only [he]

theorem Presented.power {x : H} {f : Field 2 → ℝ} (hx : Presented T C Ω B x f)
    (h : Probe.Clock C Ω) (b : Cut) {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Presented T C Ω B ((Probe.damp C s (B b) ^ n) x)
      (fun w => middle T b s n w * f (move (Pi.single 0 (2*s*(n:ℝ))) w)) := by
  induction n with
  | zero =>
    simpa only [pow_zero,one_apply_eq_self,middle,Finset.range_zero,Finset.prod_empty,
      one_mul,Nat.cast_zero,mul_zero,Pi.single_zero,move_zero] using hx
  | succ n ih =>
    have hh := (ih.insert b hs).heat h hs.le
    rw [pow_succ',mul_apply_eq_comp]
    change Presented T C Ω B (C ((s:ℂ)*Complex.I)
      (B b (C ((s:ℂ)*Complex.I) ((Probe.damp C s (B b) ^ n) x)))) _
    simpa only [middle_succ,move_add,← Pi.single_add,mul_assoc,Nat.cast_succ,
      show 2*(s*((n:ℝ)+1)) = 2*(s*(n:ℝ)) + (s+s) by ring] using hh

theorem Wick.power_pair {S : LatticeFamily} (hS : IsRawField S) (hQ : Q ∈ family S)
    (h : Wick T C Ω B) (b : Cut) {s : ℝ} (hs : 0 < s) (n : ℕ)
    {l : Steps} (hl : Positive l) :
    ⟪act C B l Ω,(Probe.damp C s (B b) ^ n) (act C B l Ω)⟫_ℂ =
      ((∫ w, observeNeg T l 0 w * (middle T b s n w *
        observe T l (2*s*(n:ℝ)) w) ∂Q.toMeasure : ℝ) : ℂ) := by
  have hx := (present h.clock T B hl).power h.clock b hs n
  simpa only [observe_move,zero_add] using Wick.pair hS hQ h hl hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
