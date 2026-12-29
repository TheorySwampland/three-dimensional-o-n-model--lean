module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Height
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral
import Mathlib.Tactic.Abel

/-! Centering in the stationary quotient removes its entire zero-energy band. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Finset Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates packetGreen packetGreen_poisson packetGreenConstant_read)
open Letter.Period.Neutral (center center_apply posterior_unit)
open Letter.Period.Mark.Slice (Order move order_move order_top order_zero)
open Letter.Center (reading)
open Meet.Restart.Layer (unitTest)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open LocalTest (regular)
open Band (Spectrum levels level_mem level_range)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} (V : Spectrum s T)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "I₀" => Band.EnergyIndex v T 0
local notation "e₀" => (embed (unitTest v.estimates) : Test)

private theorem zero_motion (i : I₀) (x : Test) :
    V.entry a M i (x - posterior s x) =
      -∑ j, a.eval M ((V.layer 0).increment i j) * V.entry a M j x := by
  have h := V.motion a M i x
  simp only [neg_zero, Real.rpow_zero, one_smul] at h
  change a.eval M ((V.dual 0).row i (x - posterior s x)) = _
  rw [map_sub, map_sub]
  change V.entry a M i x - V.entry a M i (posterior s x) = _
  rw [h]
  abel

private theorem zero_embed (i : I₀) (f : regular v.fixed) :
    V.entry a M i (center s (embed f)) =
      -∑ j, a.eval M ((V.layer 0).increment i j) * V.entry a M j (center s (packetGreen s f)) := by
  have hc : center s (packetGreen s f) - posterior s (center s (packetGreen s f)) =
      packetGreen s f - posterior s (packetGreen s f) := by
    simp only [center_apply, map_sub, map_smul, posterior_unit]
    abel
  rw [← zero_motion, hc, packetGreen_poisson, center_apply, Spectrum.entry, Spectrum.entry]
  simp only [map_sub, map_smul, smul_eq_mul, map_mul, packetGreenConstant_read s a M f]

private theorem zero_of_order (n : ℕ) (L : Dual ℝ B) (hL : Order (a.eval M) n L)
    (i : I₀) (x : Test) :
    L (V.entry a M i (center s x)) = 0 := by
  induction n generalizing L i x with
  | zero => exact order_zero (a.eval M) hL _
  | succ n ih =>
    have he (f : regular v.fixed) : L (V.entry a M i (center s (embed f))) = 0 := by
      rw [zero_embed, map_neg, map_sum, sum_eq_zero, neg_zero]
      intro j _
      exact ih _ (order_move _ hL ((V.layer 0).zero i j)) j (packetGreen s f)
    obtain ⟨u, hu⟩ := remainder x
    let E := (V.dual 0).row i |>.comp (center s)
    have h := congrArg (fun y => L (a.eval M (E y))) hu
    have h0 : L (a.eval M (E (embed (term 0 x)))) = 0 := he _
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, map_mul, h0, sub_zero] at h
    change L (a.eval M (E x)) = 0
    rw [h]
    refine sum_eq_zero fun j _ => ?_
    exact ih _ (order_move _ hL (constantCoeff_X j)) i (u j)

theorem center_zero (i : I₀) (x : Test) :
    V.entry a M i (x - reading s.dynamics.Q x • e₀) = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro L
  exact zero_of_order V a M (M + 1) L (order_top _ (a.eval_tail M) L) i x

theorem center_above :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ x : Test,
      V.Above a M δ (x - reading s.dynamics.Q x • e₀) := by
  let S := insert 1 ((levels v T).filter fun e => 0 < e)
  have hS : S.Nonempty := ⟨1, mem_insert_self _ _⟩
  let δ := S.min' hS
  have hb : δ ∈ S := S.min'_mem hS
  have hδ : 0 < δ := by
    rcases mem_insert.mp hb with h | h
    · rw [h]; exact zero_lt_one
    · exact (mem_filter.mp h).2
  refine ⟨δ, hδ, S.min'_le _ (mem_insert_self _ _), ?_⟩
  intro x e he i
  have h0 := (level_range (level_mem i)).1
  rcases h0.eq_or_lt with hz | hp
  · subst e
    exact center_zero V a M i x
  · exact (not_lt_of_ge (S.min'_le _ (mem_insert_of_mem (mem_filter.mpr ⟨level_mem i, hp⟩))) he).elim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
