module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Turn

/-! Averaging the matched tests preserves all low coefficients and leaves the box unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet (Localized)
open Smooth (turn)
open Band (Spectrum)

def Invariant (x : Test) := ∀ g : Group3, turn v r g x = x

structure Chosen (V : Spectrum s 3) (w : Neutral s) (N : ℕ) (H : Fin r → Test) : Prop where
  supported : ∀ j d, Localized N (term d (H j))
  fixed : ∀ j, Invariant (H j)
  error : ∀ j, V.Above a M 4 (H j - w.centered j)

theorem local_average {N : ℕ} {x : regular v.fixed} (h : Localized N x) :
    Localized N (v.U.reynolds v.fixed x) := by
  rw [v.U.reynolds_apply]
  refine (Letter.Packet.cylinder v.fixed N).smul_mem _ (Submodule.sum_mem _ fun g _ => ?_)
  change Localized N (v.U.onTest v.fixed g x)
  unfold Localized at h
  rw [Localized,v.U.onTest_apply,v.U.operator_localize,h]

def average (v : Model Q Δ m A) (r : ℕ) : Module.End (MvPowerSeries (Fin r) ℝ)
    (Series (Fin r) (regular v.fixed)) := linear (v.U.reynolds v.fixed)

theorem invariant_average (x : Test) : Invariant (average v r x) := by
  intro g
  apply Series.ext
  intro d
  rw [turn,average,term_linear,term_linear,v.U.reynolds_invariant]

theorem average_fixed {x : Series (Fin r) (regular v.fixed)} (h : Invariant x) : average v r x = x := by
  apply Series.ext
  intro d
  rw [average,term_linear]
  apply v.U.reynolds_fixed
  intro g
  have he := congrArg (term d) (h g)
  rwa [turn,term_linear] at he

theorem average_rule (x : Test) :
    average v r x = (C (Fintype.card Group3:ℝ)⁻¹ : R) • ∑ g : Group3, turn v r g x := by
  apply Series.ext
  intro d
  simp only [average,turn,term_linear,v.U.reynolds_apply,term_C,map_sum]

variable {a M} {V : Spectrum s 3} {x : Series (Fin r) (regular v.fixed)}

theorem average_high (h : V.Above a M 4 x) : V.Above a M 4 (average v r x) := by
  intro d hd i
  have hz (g : Group3) : V.entry a M i (turn v r g x) = 0 := by
    rw [Smooth.turn_entry a M g V (Band.level_range (Band.level_mem i)).2]
    exact sum_eq_zero fun j _ => by rw [h d hd j,mul_zero]
  rw [average_rule,Band.Spectrum.entry,map_smul,smul_eq_mul,map_mul,map_sum,map_sum]
  exact mul_eq_zero_of_right _ (sum_eq_zero fun g _ => hz g)

variable (a M)

set_option maxHeartbeats 1400000 in
theorem choose (V : Spectrum s 3) (w : Neutral s) : ∃ N H, Chosen a M V w N H := by
  obtain ⟨N,D,hd,he⟩ := match_rows a M V
  refine ⟨N,fun j => average v r (linear D (w.centered j)),?_,
    fun j => invariant_average _,?_⟩
  · intro j d
    rw [average,term_linear,term_linear]
    exact local_average (hd _)
  intro j
  have hh : V.Above a M 4 (linear D (w.centered j) - w.centered j) := by
    intro d _ i
    rw [Band.Spectrum.entry,map_sub,map_sub,sub_eq_zero]
    exact he _ _ _
  have hx : Invariant (w.centered j) := fun g => Smooth.turn_centered g w j
  have hi := average_high hh
  rwa [map_sub,average_fixed hx] at hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
