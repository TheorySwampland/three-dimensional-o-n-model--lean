module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Whole

/-! The contribution from the discarded tests is summable after any dual reading of the stationary algebra. -/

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
open Letter.Period.Mark
open Letter.Period.Mark.Slice (Order)
open Band (Spectrum readings)

local notation "Y₀" => fun (L : Dual ℝ B) (x : Test) (n : ℕ) =>
  Slice.read (a.eval M) M L ((whole s^n) x)

variable {V : Spectrum s 3} {x : Series (Fin r) (regular v.fixed)}

set_option maxRecDepth 2200 in
theorem slice_fixed (hx : Invariant x) (L : Dual ℝ B) :
    v.U.reynolds v.fixed (Slice.read (a.eval M) M L x) = Slice.read (a.eval M) M L x := by
  apply v.U.reynolds_fixed
  intro g
  have he := hx g
  unfold Smooth.turn at he
  rw [← Slice.read_linear,he]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 2200 in
theorem negligible (hx : Invariant x) (hh : V.Above a M 4 x) (j : ℕ)
    (L : Dual ℝ B) (hL : Order (a.eval M) j L) : Absolute ((Y₀) L x) := by
  induction j generalizing L with
  | zero =>
    intro k p _
    simp only [Slice.zero_vector (a.eval M) (a.eval_tail M) hL,Band.Path.size_zero]
    exact summable_zero
  | succ j ih =>
    let I := (Jet.box (Fin r) M).erase 0
    have hm (c : Fin r →₀ ℕ) (hc : c ∈ I) : Absolute ((Y₀) (shifted a M L c) x) :=
      ih _ (Band.Spectrum.lower_order a M hL (mem_erase.mp hc).1)
    have hd := along_whole a M hx hh
    refine residual a V ((Y₀) L x) ?_ ?_ ?_
    · intro n
      apply v.U.reynolds_fixed
      intro g
      have hj := (hd n).1 g
      unfold Smooth.turn at hj
      rw [← Slice.read_linear,hj]
    · intro i
      let d := Band.modeDegree v 3 i
      let k : Band.EnergyIndex v 3 d := ⟨i,rfl⟩
      have hl := (Band.modeDegree_range v 3 i).2
      have hr (c : Fin r →₀ ℕ) (hc : c ∈ I) :=
        read_absolute (v := v) ((V.dual d).controlled V.cutoff hl V.outside V.inside k c) (hm c hc)
      have hn (n : ℕ) : readings v 3 ((Y₀) L x n) i =
          - ∑ c ∈ I, (V.dual d).coefficient k c ((Y₀) (shifted a M L c) x n) := by
        have he := V.entry_head a M k L ((whole s^n) x)
        rw [(hd n).2 d (hl.trans_lt (by norm_num)) k,map_zero] at he
        exact eq_neg_of_add_eq_zero_left he.symm
      simp_rw [hn,norm_neg]
      exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
        (summable_sum hr)
    · have hs := sum_absolute I
        (fun c n => Letter.Period.Mark.Shift.piece (whole s) c ((Y₀) (shifted a M L c) x n))
        (fun c hc => (admits_piece s c).run (hm c hc))
      simp only [pow_succ',mul_apply_eq_comp,drive]
      exact hs

theorem discard (hx : Invariant x) (hh : V.Above a M 4 x) (L : Dual ℝ B) :
    Absolute fun n : ℕ => Slice.read (a.eval M) M L ((whole s^n) x) :=
  negligible a M hx hh (M+1) L (Slice.order_top (a.eval M) (a.eval_tail M) L)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
