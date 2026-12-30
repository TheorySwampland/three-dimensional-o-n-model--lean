module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Primitive.Control
import Mathlib.Tactic.Linarith

/-! Stop before the requested wall. The last interval is no wider
than the largest permitted logarithmic step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive

open Real Set

theorem Control.walk (p : Control) {P : ℝ → Prop} {x t : ℝ} (ht : x ≤ t) (hx : P x)
    (move : ∀ z ∈ Icc x t, z + p.span ≤ t → P z →
      ∃ B ∈ Icc 4 p.C, P (z + log B)) :
    ∃ z ∈ Icc x t, t - p.span ≤ z ∧ P z := by
  have hp : 0 < log 4 := log_pos (by norm_num)
  have aux (n : ℕ) (y : ℝ) (hy : y ∈ Icc x t) (hn : t-y ≤ (n:ℝ)*log 4) (h : P y) :
      ∃ z ∈ Icc x t, t-p.span ≤ z ∧ P z := by
    induction n generalizing y with
    | zero =>
      rw [Nat.cast_zero,zero_mul] at hn
      exact ⟨y,hy,by linarith only [hn,p.span_pos],h⟩
    | succ n ih =>
      rcases le_or_gt (t-p.span) y with hstop | hnext
      · exact ⟨y,hy,hstop,h⟩
      obtain ⟨B,hB,hm⟩ := move y hy (by linarith only [hnext]) h
      obtain ⟨hl,hu⟩ := p.step hB
      rw [Nat.cast_succ,add_mul,one_mul] at hn
      exact ih _ ⟨by linarith only [hy.1,hp,hl],by linarith only [hnext,hu]⟩
        (by linarith only [hn,hl]) hm
  obtain ⟨n,hn⟩ := exists_nat_ge ((t-x)/log 4)
  exact aux n x ⟨le_rfl,ht⟩ ((div_le_iff₀ hp).mp hn) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Primitive
