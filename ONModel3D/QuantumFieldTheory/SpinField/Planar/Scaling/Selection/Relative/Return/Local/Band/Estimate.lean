module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound.Forced

/-! Each finite-order stationary measurement of a digit path
obeys the decay rate of the energy threshold. The constants are
uniform in the starting point and in the length of the segment. -/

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

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path (Sized)
open Letter.Period.Local.Control (size_sub)

open Digit.Hole (ShiftedTail ancestor)

variable {γ : ℝ}

private theorem trace_order (hs : ShiftedTail v) (hγ : γ ≤ T) (D n : ℕ)
    (L : Dual ℝ B) (hl : Order (a.eval M) n L) :
    Sized v M (b ^ (-γ)) (V.allowed a M γ D) (trace a M L) := by
  induction n generalizing L with
  | zero =>
    refine Sized.zero.congr fun u t x _ => ?_
    exact (Slice.zero_vector (a.eval M) (a.eval_tail M) hl (walk s u t x)).symm
  | succ n ih =>
    have h : V.Lower a M γ D L := fun c hc =>
      ih _ (lower_order a M hl (mem_erase.mp hc).1)
    have hR : Sized v M (b ^ (-γ)) (V.allowed a M γ D) (V.residual a M L) := by
      refine Path.forced_growth (L := D) (P := V.allowed a M γ D)
        (Y := V.residual a M L) hs V.cutoff hγ (fun _ _ _ hx => hx.2) ?_
        (fun u t x _ => V.residual_kernel a M L u t x)
        (fun u t x _ => V.residual_step a M L u t x)
        (V.residual_start a M L) (V.forcing_sized a M L h)
      exact fun _ t _ hx => ⟨hx.1,fun j k hj => hx.2 j k (hj.trans (Nat.le_succ t))⟩
    refine (Sized.add (rate_positive v γ) hR (V.retained_sized a M L h)).congr
      fun u t x _ => ?_
    exact sub_add_cancel _ _

theorem trace_sized (hs : ShiftedTail v) (hγ : γ ≤ T) (D : ℕ) (L : Dual ℝ B) :
    Sized v M (b ^ (-γ)) (V.allowed a M γ D) (trace a M L) :=
  V.trace_order a M hs hγ D (M+1) L (order_top (a.eval M) (a.eval_tail M) L)

theorem trace_bound (hs : ShiftedTail v) (hγ : γ ≤ T) (D : ℕ) (L : Dual ℝ B)
    (k p : ℕ) (hp : 2 ≤ p) :
    ∃ N l q : ℕ, 2 ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ u t x, Ready m D u t → V.Above a M γ x →
        size v.fixed k p (trace a M L u t x).val ≤
          (t+1:ℝ)^N * (b ^ (-γ))^t * (C * amount v M l q x) := by
  obtain ⟨N,G,⟨l,q,hq,C,hC,hG⟩,_,h⟩ := V.trace_sized a M hs hγ D L k p hp
  refine ⟨N,l,q,hq,C,hC,fun u t x hr hx =>
    (h u t x ⟨hx,hr⟩).trans (mul_le_mul_of_nonneg_left (hG x) ?_)⟩
  exact mul_nonneg (by positivity) (pow_nonneg (rate_positive v γ).le _)

theorem segment_bound (hs : ShiftedTail v) (hγ : γ ≤ T) (D : ℕ) (L : Dual ℝ B)
    (k p : ℕ) (hp : 2 ≤ p) :
    ∃ N l q : ℕ, 2 ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ (u : Site) (n : ℕ), Ready m D u n →
        ∀ j t : ℕ, j + t ≤ n →
          ∀ x, V.Above a M γ x →
            size v.fixed k p (trace a M L (ancestor m j u) t x).val ≤
              (t+1:ℝ)^N * (b ^ (-γ))^t * (C * amount v M l q x) := by
  obtain ⟨N,l,q,hq,C,hC,h⟩ := V.trace_bound a M hs hγ D L k p hp
  refine ⟨N,l,q,hq,C,hC,fun u n hu j t ht x hx => h _ _ _ ?_ hx⟩
  intro i d hi hd
  rw [← Digit.Hole.ancestor_add]
  exact hu _ d (by omega) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Spectrum
end
