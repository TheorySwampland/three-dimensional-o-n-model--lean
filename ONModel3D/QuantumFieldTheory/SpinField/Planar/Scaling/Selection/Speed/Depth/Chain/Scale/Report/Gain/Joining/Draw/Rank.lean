module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Shift
import Mathlib.Tactic.Linarith

/-! A finite numerical ordering agrees locally with the full
phase order. Only that agreement inside the conditioning windows
and a bound on the range of the numbers are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw

open Finset Filter Reference
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Trial (Joint)
open scoped Classical
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

section Distance

variable {i j k : Site} {a b c : ℕ}

theorem window_eq : i ∈ Trace.window a j ↔ ‖i-j‖ ≤ (a:ℝ) := by
  rw [Trace.window_iff,mem_box_norm,sub_eq_add_neg,add_comm i]

theorem reverse_window (h : i ∈ Trace.window a j) : j ∈ Trace.window a i := by
  rw [window_eq,norm_sub_rev]
  exact window_eq.mp h

theorem move_window (h : i ∈ Trace.window a j) (z : Site) : z+i ∈ Trace.window a (z+j) := by
  rw [window_eq,add_sub_add_left_eq_sub]
  exact window_eq.mp h

theorem wider (h : i ∈ Trace.window a j) (hab : a ≤ b) : i ∈ Trace.window b j :=
  window_eq.mpr ((window_eq.mp h).trans (Nat.cast_le.mpr hab))

theorem between (h : i ∈ Trace.window a j) (h' : j ∈ Trace.window b k) (ha : a+b ≤ c) :
    i ∈ Trace.window c k := by
  apply window_eq.mpr
  rw [← sub_add_sub_cancel i j k]
  refine (norm_add_le _ _).trans ((add_le_add (window_eq.mp h) (window_eq.mp h')).trans ?_)
  exact_mod_cast ha

theorem reach (h : i ∈ Trace.window a j) (h' : j ∈ box b) (ha : a+b ≤ c) :
    i ∈ box c := by
  rw [mem_box_norm,← sub_add_cancel i j]
  refine (norm_add_le _ _).trans ((add_le_add (window_eq.mp h) (mem_box_norm.mp h')).trans ?_)
  exact_mod_cast ha

end Distance

variable {Ω Θ U V C E : Type} {s m R R' p l L L' n : ℕ}
    {W : Tape Ω Θ U V C E s m R} {t : Θ}

theorem Tape.past_total (W : Tape Ω Θ U V C E s m R) (p : ℕ) (t : Θ) (e a : Task s R) :
    W.past p t e a ∨ e = a ∨ W.past p t a e := by
  rcases lt_trichotomy a.1 e.1 with h|h|h
  · exact .inl (.inl h)
  · rcases lt_trichotomy (Phase.address p (W.phase t e.1+a.2.val))
        (Phase.address p (W.phase t e.1+e.2.val)) with ha|ha|ha
    · exact .inl (.inr ⟨h,ha⟩)
    · exact .inr (.inl (Prod.ext h.symm
        (Subtype.ext (add_left_cancel (Phase.address_injective _ ha)).symm)))
    exact .inr (.inr (.inr ⟨h.symm,by unfold prior; rwa [h]⟩))
  exact .inr (.inr (.inl h))

structure Ranked (W : Tape Ω Θ U V C E s m R) (p l : ℕ) (t : Θ)
    (H : ℕ) (f : Task s R → ℕ) : Prop where
  bound : ∀ e, f e ≤ H
  before : ∀ (e a : Task s R), a.2.val ∈ Trace.window l e.2.val → W.past p t e a → f a < f e

theorem Coloring.ranked {d : ℕ} (h : Coloring p d L) (hl : l ≤ 2*L)
    (W : Tape Ω Θ U V C E s m R) (t : Θ) :
    ∃ f, Ranked W p l t (s*(d*L^3+1)) f := by
  obtain ⟨g,hg,h⟩ := h
  let w (a : Task s R) := W.phase t a.1 + a.2.val
  let K := d*L^3+1
  have hx (a : Task s R) : g (w a) < K := Nat.lt_succ_of_le (hg _)
  refine ⟨fun a => a.1.val*K + g (w a),?_,?_⟩
  · intro a
    have ha := Nat.mul_le_mul_right K a.1.isLt
    rw [Nat.succ_mul] at ha
    change a.1.val*K + g (w a) ≤ s*K
    have := hx a
    omega
  intro e a ha hp
  rcases hp with h₀|⟨h₀,h₁⟩
  · have hf := Nat.mul_le_mul_right K (show a.1.val+1 ≤ e.1.val from h₀)
    rw [Nat.succ_mul] at hf
    have := hx a
    omega
  unfold w
  rw [h₀]
  have hz := h _ _ (move_window (wider ha hl) (W.phase t e.1)) h₁
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw
end
