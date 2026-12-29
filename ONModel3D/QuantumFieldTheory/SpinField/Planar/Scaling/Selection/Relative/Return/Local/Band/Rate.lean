module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Off
import Mathlib.Tactic.Linarith

/-! An induction on energy intervals of length one, followed by the
stationary order, gives the sharp rate for all retained coordinates.
No geometric restriction on the digit path is used for these rows. -/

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

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path (Priced Growth amount walk Ready)
open Letter.Period.Local.Control (Bound size_smul size_mono)
open Letter.Period.Mark
open Letter.Period.Mark.Slice (Order move move_apply order_move order_zero order_top)
open UniqueCFT.Rigidity.Arc (Jet)
open Meet.Reading.Orbit.Moment (size size_nonneg)

variable {γ : ℝ}

private theorem below_rate (hd : d < γ) (i : I) (L : Dual ℝ B) :
    V.Cost a M γ (V.value a M i L) := by
  refine Cost.zero.congr fun u t x h => ?_
  rw [value,(h.walk u t) d hd,map_zero]

private theorem same_rate (hγ : γ ≤ d) (i : I) (L : Dual ℝ B)
    (hR : V.Cost a M γ (fun u t x =>
      V.off a M i L u t x +
        ∑ j, V.shifted a M j (move L (a.eval M ((V.layer d).increment i j))) u t x)) :
    V.Cost a M γ (V.value a M i L) := by
  have h₀ : ∃ G : Test → ℝ, Priced v M G ∧ ∀ u x, ‖V.value a M i L u 0 x‖ ≤ G x :=
    ⟨_,V.entry_priced a M i L,fun u x => by rw [value,Path.walk_zero]⟩
  unfold Cost at hR ⊢
  refine Growth.of_start (rate_positive v γ) (fun _ _ _ h => h) h₀
    (hR.smul (rate_positive v d).le) ?_
  intro u t x _
  rw [value_step,norm_mul,Real.norm_of_nonneg (rate_positive v d).le]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (rate_positive v d).le).trans ?_
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (rate_le v hγ) (norm_nonneg _)) le_rfl

private theorem raise_rate (hγ : γ ≤ d)
    (hl : ∀ e ≤ d-1, ∀ (j : EnergyIndex v T e) (D : Dual ℝ B),
      V.Cost a M γ (V.value a M j D)) (n : ℕ)
    (L : Dual ℝ B) (hL : Order (a.eval M) n L) (i : I) :
    V.Cost a M γ (V.value a M i L) := by
  induction n generalizing i L with
  | zero =>
    refine Cost.zero.congr fun u t x _ => ?_
    exact (order_zero (a.eval M) hL _).symm
  | succ n ih =>
    let Z (j : I) := move L (a.eval M ((V.layer d).increment i j))
    have hZ (j : I) : Order (a.eval M) n (Z j) :=
      order_move (a.eval M) hL ((V.layer d).zero i j)
    have hs (j : I) : V.Cost a M γ (V.shifted a M j (Z j)) :=
      V.shifted_cost a M (ih _ (hZ j) j) (V.off_cost a M hl j _)
    have he := Cost.sum (U := univ) (K := fun j => V.shifted a M j (Z j))
      (fun j _ => hs j)
    exact V.same_rate a M hγ i L ((V.off_cost a M hl i L).add he)

theorem value_cost (γ : ℝ) (i : I) (L : Dual ℝ B) :
    V.Cost a M γ (V.value a M i L) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (d-γ)
  induction N generalizing d i L with
  | zero =>
    rw [Nat.cast_zero,sub_neg] at hN
    exact V.below_rate a M hN i L
  | succ N ih =>
    rcases lt_or_ge d γ with h|h
    · exact V.below_rate a M h i L
    rw [Nat.cast_succ] at hN
    refine V.raise_rate a M h ?_ (M+1) L (order_top (a.eval M) (a.eval_tail M) L) i
    intro e he j D
    exact ih j D (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
