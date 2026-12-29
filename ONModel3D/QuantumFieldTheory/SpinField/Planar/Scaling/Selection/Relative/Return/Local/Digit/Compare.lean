module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Packet

/-! On the first nonzero energy, the pressure transfer is its
actual volume times the posterior. The real multipliers on the two
sides must agree even over a nonreduced stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer Setup)
open Letter.Period (StationaryCoordinates Neutral)
open Letter.Period.Mark.Slice (Order order_zero order_move order_top)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open Meet.Restart.Layer (block)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}
    (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (w : Neutral s)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "PS" => MvPowerSeries (Fin r) ℝ
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)

theorem compare (inputs : Fin r → Series (Fin r) (regular v.fixed))
    (hY : ∀ j (L : Test →ₗ[PS] PS),
      a.eval M (L (posterior s (linear (block v.fixed v.homogeneous) (inputs j)))) =
      a.eval M (L (inputs j + ∑ k, w.increment k j • inputs k)))
    (hd : d ≤ 3) (hi : Inner v) (j : Fin r)
    (hl : Below (s := s) he a M d (inputs j)) (i : EnergyIndex v d) :
    (b^d) • (a.eval M (p.row i (inputs j)) + ∑ k,
      a.eval M (w.increment k j) * a.eval M (p.row i (inputs k))) =
    (b^3) • (a.eval M (p.row i (inputs j)) + ∑ k,
      a.eval M (z.increment i k) * a.eval M (p.row k (inputs j))) := by
  have hm := congrArg (a.eval M) (p.motion i (linear (block v.fixed v.homogeneous) (inputs j)))
  rw [rescale,LinearMap.smul_apply,map_smul,smul_eq_mul,map_mul,hY,c_eq_algebraMap,
    AlgHom.commutes,← Algebra.smul_def] at hm
  simp only [map_add,map_sum,map_smul,smul_eq_mul,map_mul,p.collect a M hd hi hl] at hm
  simpa only [mul_smul_comm,← smul_sum,← smul_add] using hm

theorem nonresonant (inputs : Fin r → Series (Fin r) (regular v.fixed))
    (hY : ∀ j (L : Test →ₗ[PS] PS),
      a.eval M (L (posterior s (linear (block v.fixed v.homogeneous) (inputs j)))) =
      a.eval M (L (inputs j + ∑ k, w.increment k j • inputs k)))
    (hd : d < 3) (hi : Inner v)
    (hl : ∀ j, Below (s := s) he a M d (inputs j)) (i : EnergyIndex v d) (j : Fin r) :
    a.eval M (p.row i (inputs j)) = 0 := by
  have hn : b^d ≠ b^3 := by
    rw [← Real.rpow_ofNat b 3]
    exact (Real.rpow_lt_rpow_of_exponent_lt (one_lt_two.trans v.wide) hd).ne
  have he (n : ℕ) (L : Dual ℝ B) (hL : Order (a.eval M) n L)
      (i : EnergyIndex v d) (j : Fin r) : L (a.eval M (p.row i (inputs j))) = 0 := by
    induction n generalizing L i j with
    | zero => exact order_zero _ hL _
    | succ n ih =>
      have hw (k : Fin r) :
          L (a.eval M (w.increment k j) * a.eval M (p.row i (inputs k))) = 0 :=
        ih _ (order_move (a.eval M) hL (w.zero k j)) i k
      have hz (k : EnergyIndex v d) :
          L (a.eval M (z.increment i k) * a.eval M (p.row k (inputs j))) = 0 :=
        ih _ (order_move (a.eval M) hL (z.zero i k)) k j
      have h := congrArg L (p.compare a M w inputs hY hd.le hi j (hl j) i)
      simp only [map_smul,map_add,map_sum,hw,hz,sum_const_zero,add_zero,smul_eq_mul] at h
      exact (mul_eq_mul_right_iff.mp h).resolve_left hn
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ]
  exact fun L => he (M+1) L (order_top (a.eval M) (a.eval_tail M) L) i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
