module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Size

/-! Formal reverse transport along a balanced lattice path agrees
with the stepwise digits. Every consecutive segment starts at its
actual ancestor and has the corresponding translated ordinary power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open LocalTest (regular reverse)
open Meet.Restart.Layer (shiftMap shiftMap_add shiftMap_zero)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Digit.Hole (ancestor digit digit_at_ancestor residue radius FitsSegment)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}

def Ready (m L : ℕ) (u : Site) (k : ℕ) : Prop :=
  ∀ start n : ℕ, start+n ≤ k → L ≤ n → FitsSegment m L n (residue m n (ancestor m start u))

theorem common {m : ℕ} (hm : 1 ≤ m) (k : ℕ) {q : ℕ} (u : Fin q → Site) :
    ∃ a ∈ box (radius m k), ∀ i : Fin q, Ready m (2*q+2) (u i+a) k :=
  Digit.Hole.common_segment hm k u

variable (s : Setup v r)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous

def walk (u : Site) (n : ℕ) (x : Test) : Test :=
  ((posterior s)^n) (linear (S (residue m n u)) x)

theorem shift_power (u : Site) (n : ℕ) (x : Test) :
    linear (S u) (((posterior s)^n) x) =
      ((posterior s)^n) (linear (S ((width m)^n • u)) x) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h (w : Site) (y : Test) :
        linear (S w) (posterior s y) = posterior s (linear (S (width m • w)) y) :=
      (posterior_translate_series s w y).symm
    rw [pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,h,ih,pow_succ,mul_smul]

@[simp] theorem walk_zero (u : Site) (x : Test) : walk s u 0 x = x := by
  simp only [walk,pow_zero,one_apply_eq_self,residue,Digit.Hole.ancestor_zero,one_nsmul,sub_self,
    shiftMap_zero]
  apply Series.ext
  intro a
  rw [term_linear,one_apply_eq_self]

theorem walk_succ (u : Site) (n : ℕ) (x : Test) :
    walk s u (n+1) x = posterior s (linear (S (digit m n u)) (walk s u n x)) := by
  simp only [walk]
  rw [shift_power,pow_succ',mul_apply_eq_comp,Digit.Hole.residue_succ,
    add_comm (residue m n u),shiftMap_add]
  apply congrArg (fun y => posterior s (((posterior s)^n) y))
  apply Series.ext
  intro a
  rw [term_linear,LinearMap.comp_apply,term_linear,term_linear]

theorem walk_add (u : Site) (start n : ℕ) (x : Test) :
    walk s (ancestor m start u) n (walk s u start x) = walk s u (start+n) x := by
  induction n with
  | zero => rw [walk_zero,add_zero]
  | succ n ih =>
    rw [walk_succ,ih,Nat.add_succ,walk_succ]
    have he := digit_at_ancestor m start n u
    rw [Nat.add_comm n start] at he
    rw [he]

theorem term_posterior (x : Test) :
    term 0 (posterior s x) = reverse v.estimates (term 0 x) := by
  rw [posterior,lift_initial,
    (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches.start]

theorem term_posterior_power (n : ℕ) (x : Test) :
    term 0 (((posterior s)^n) x) = ((reverse v.estimates)^n) (term 0 x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (posterior s),pow_succ' (reverse v.estimates),
      mul_apply_eq_comp,mul_apply_eq_comp,term_posterior,ih]

theorem walk_initial (u : Site) (n : ℕ) (x : Test) :
    term 0 (walk s u n x) =
      ((reverse v.estimates)^n) (S (residue m n u) (term 0 x)) := by
  rw [walk,term_posterior_power,term_linear]

theorem segment_initial (u : Site) (start n : ℕ) (x : Test) :
    term 0 (walk s (ancestor m start u) n x) =
      ((reverse v.estimates)^n) (S (residue m n (ancestor m start u)) (term 0 x)) :=
  walk_initial s _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
