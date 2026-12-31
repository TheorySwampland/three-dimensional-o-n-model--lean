module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Residual

/-! The sum of all digits preserves the invariant high sector. Its coefficients are continuous between regular layers. -/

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

open Letter.Packet (Absolute)
open Meet.Restart.Layer (advance block)
open Band (Spectrum)
open Letter.Period.Mark
open Slice (move Order)
open Smooth (turn)
open Recovery.Letter.Restart.Symmetry (Group3)

local notation "P₀" => advance v.homogeneous v.estimates
local notation "D₀" => block v.fixed v.homogeneous

def whole (s : Setup v r) : Module.End R Test := (Selection.Return.Local.posterior s).comp (linear D₀)

theorem whole_sum (x : Test) :
    whole s x = ∑ i ∈ box m, Selection.Return.Local.posterior s (linear (S i) x) := by
  rw [whole,LinearMap.comp_apply,← map_sum]
  apply congrArg (Selection.Return.Local.posterior s)
  apply Series.ext
  intro d
  simp only [term_linear,block,LinearMap.sum_apply,map_sum]

theorem turn_whole (g : Group3) (x : Test) :
    turn v r g (whole s x) = whole s (turn v r g x) := by
  rw [whole,LinearMap.comp_apply,Smooth.turn_posterior,LinearMap.comp_apply]
  apply congrArg (Selection.Return.Local.posterior s)
  apply Series.ext
  intro d
  simp only [turn,term_linear,v.U.onTest_block]

theorem above_whole {V : Spectrum s 3} {x : Series (Fin r) (regular v.fixed)}
    (h : V.Above a M 4 x) : V.Above a M 4 (whole s x) := by
  intro d hd i
  rw [whole_sum,Band.Spectrum.entry,map_sum,map_sum]
  exact sum_eq_zero fun j _ => (h.shift j).step d hd i

theorem along_whole {V : Spectrum s 3} {x : Series (Fin r) (regular v.fixed)}
    (hh : Invariant x) (h : V.Above a M 4 x) (n : ℕ) :
    Invariant ((whole s^n) x) ∧ V.Above a M 4 ((whole s^n) x) := by
  induction n with
  | zero => exact ⟨hh,h⟩
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact ⟨fun g => by rw [turn_whole,ih.1 g],above_whole a M ih.2⟩

theorem whole_piece (d : Fin r →₀ ℕ) (x : regular v.fixed) :
    Shift.piece (whole s) d x = s.dynamics.T s.dynamics.potential d (D₀ x) := by
  change term d (Selection.Return.Local.posterior s (linear D₀ (embed x))) = _
  rw [linear_embed,Selection.Return.Local.posterior,lift_embed]

theorem piece_zero (s : Setup v r) : Shift.piece (whole s) 0 = P₀ := by
  apply LinearMap.ext
  intro x
  rw [whole_piece,(s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches.start]
  rfl

theorem admits_block (v : Model Q Δ m A) : Admits (block v.fixed v.homogeneous) := by
  apply extends_admits
  refine ⟨∑ u ∈ box m, Meet.Restart.Layer.translate v.homogeneous u,fun x => ?_⟩
  rw [_root_.sum_apply,block,LinearMap.sum_apply,Submodule.coe_sum]
  rfl

theorem admits_piece (s : Setup v r) (d : Fin r →₀ ℕ) : Admits (Shift.piece (whole s) d) := by
  have hc : Admits (s.dynamics.T s.dynamics.potential d) := by
    refine (Letter.Period.Local.Control.posterior
      (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches d 0 2 le_rfl).mono ?_
    exact fun x => Letter.Center.Test.norm_le _
  simp only [Admits,whole_piece]
  exact hc.comp (admits_block v)

def shifted (L : Dual ℝ B) (c : Fin r →₀ ℕ) := move L (a.eval M (monomial c 1))

theorem drive (L : Dual ℝ B) (x : Test) :
    Slice.read (a.eval M) M L (whole s x) - P₀ (Slice.read (a.eval M) M L x) =
      ∑ c ∈ (Jet.box (Fin r) M).erase 0, Shift.piece (whole s) c
        (Slice.read (a.eval M) M (shifted a M L c) x) := by
  have h : move L (a.eval M (monomial 0 1)) = L := by
    apply LinearMap.ext
    intro c
    rw [Slice.move_apply,monomial_zero_one,map_one,one_mul]
  rw [Slice.convolution (a.eval M) (a.eval_tail M),
    ← add_sum_erase _ _ (Band.Spectrum.zero_in_window _ _),h,piece_zero,add_sub_cancel_left]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
