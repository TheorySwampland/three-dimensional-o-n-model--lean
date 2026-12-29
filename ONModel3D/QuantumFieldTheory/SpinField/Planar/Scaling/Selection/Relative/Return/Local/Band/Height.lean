module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Core

/-! Lattice transport preserves every lower energy bound. Each
forward difference raises it by a full unit, even after evaluation on
a nonreduced stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Mark.Shift (lift_level)
open Letter.Center (reading)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "I" => EnergyIndex v T d

open Finset
open Letter.Period (StationaryCoordinates)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open UniqueCFT.Rigidity.Arc (QuotientRing)

variable (V : Spectrum s T)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

def Above (γ : ℝ) (x : Test) : Prop :=
  ∀ e < γ, ∀ i : EnergyIndex v T e, V.entry a M i x = 0

theorem above_column {T' : ℝ} (z : Frame s T' d) (j : EnergyIndex v T' d) :
    V.Above a M d (z.column j) := by
  intro e he i
  rw [entry,(V.dual e).distinct z he.ne,map_zero]

theorem above_high (γ : ℝ) (x : Test) : V.Above a M γ (V.high x) := by
  intro e _ i
  rw [entry,high_read,map_zero]

variable {V a M} {γ : ℝ} {x : Series (Fin r) (regular v.fixed)}

theorem Above.lower (h : V.Above a M γ x) (hd : d ≤ γ) : V.Above a M d x :=
  fun e he => h e (he.trans_le hd)

theorem Above.enlarge (h : V.Above a M γ x) (hγ : γ ≤ T)
    {T' : ℝ} (W : Spectrum s T') : W.Above a M γ x := by
  intro e he i
  have hz := (V.dual e).compatible (a.eval M) (a.eval_tail M)
    V.cutoff (he.le.trans hγ) V.outside V.inside (W.dual e) i x
  refine hz.trans (sum_eq_zero fun j _ => ?_)
  exact mul_eq_zero_of_right _ (h e he j)

theorem Above.translate (h : V.Above a M γ x) (u : Site) {e : ℝ}
    (he : e < γ+1) (i : EnergyIndex v T e) :
    V.entry a M i (linear (S u) x) = V.entry a M i x := by
  obtain ⟨N,H,ht⟩ := V.slot a M u i
  rw [ht,add_eq_left]
  refine sum_eq_zero fun k hk => sum_eq_zero fun j _ => ?_
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mem_erase.mp hk).1
  have hlt : e-k < γ := (sub_le_sub_left h₁ e).trans_lt (sub_lt_iff_lt_add.mpr he)
  rw [h _ hlt,mul_zero]

theorem Above.shift (h : V.Above a M γ x) (u : Site) :
    V.Above a M γ (linear (S u) x) := by
  intro e he i
  rw [h.translate u (he.trans (lt_add_one γ)),h _ he]

theorem Above.increment (h : V.Above a M γ x) (u : Site) :
    V.Above a M (γ+1) (Local.increment v u x) := by
  intro e he i
  rw [entry,Local.increment,LinearMap.sub_apply,one_apply_eq_self,map_sub,map_sub,
    sub_eq_zero]
  exact h.translate u he i

theorem Above.difference (h : V.Above a M γ x) (u : Site) (k : ℕ) :
    V.Above a M (γ+k) ((Local.increment v u ^ k) x) := by
  induction k with
  | zero => simpa only [pow_zero,one_apply_eq_self,Nat.cast_zero,add_zero] using h
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,Nat.cast_succ,← add_assoc]
    exact ih.increment u

theorem Above.step (h : V.Above a M γ x) :
    V.Above a M γ (posterior s x) := by
  intro e he i
  rw [motion]
  simp only [h _ he,mul_zero,sum_const_zero,add_zero,smul_zero]

theorem Above.walk (h : V.Above a M γ x) (u : Site) (n : ℕ) :
    V.Above a M γ (Path.walk s u n x) := by
  induction n with
  | zero => rw [Path.walk_zero]; exact h
  | succ n ih =>
    rw [Path.walk_succ]
    exact (ih.shift _).step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
