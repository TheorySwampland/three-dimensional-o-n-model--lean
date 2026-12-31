module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Uniform
public import Mathlib.Tactic.Linarith

/-! An absolutely summable driving term gives an absolutely summable orbit when the homogeneous orbit has a bounded time sum. -/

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
open Letter.Period.Local.Control (Bound)
open Meet.Reading.Orbit.Moment (size size_nonneg)
open Meet.Reading.Orbit.Insertion.Variation (size_add)

variable {T : ℕ → Module.End ℝ (regular v.fixed)} {k p : ℕ} {x : ℕ → regular v.fixed}

theorem add_bill (ha : ∀ x, Absolute fun n => T n x) (k : ℕ) (hp : 2 ≤ p)
    (x y : regular v.fixed) :
    bill T k p (x+y) ≤ bill T k p x + bill T k p y := by
  unfold bill
  rw [← (ha x k p hp).tsum_add (ha y k p hp)]
  refine (ha (x+y) k p hp).tsum_le_tsum (fun n => ?_) ((ha x k p hp).add (ha y k p hp))
  rw [map_add]
  exact size_add _ hp _ _

theorem driven (P D : Module.End ℝ (regular v.fixed))
    (ha : ∀ y, Absolute fun n : ℕ => (P^n) (D y))
    (hc : ∀ i : ℕ, Bound fun y => ‖((P^i) (D y)).val‖)
    (hx : ∀ n, D (x n) = x n)
    (hy : ∀ n, D (P (x n)) = P (x n))
    (he : Absolute fun n => x (n+1) - P (x n)) : Absolute x := by
  let U (n : ℕ) := (P^n).comp D
  intro k p hp
  let f (n : ℕ) := x (n+1) - P (x n)
  let b := bill U k p
  obtain ⟨j,q,hq,C,_,hb⟩ := bound_bill (T := U) ha hc k hp
  have hf : Summable (fun n => b (f n)) :=
    Summable.of_nonneg_of_le (fun _ => tsum_nonneg (fun _ => size_nonneg ..))
      (fun n => hb _) ((he j q hq).mul_left C)
  have ht (n : ℕ) : b (x n) = size v.fixed k p (x n).val + b (P (x n)) := by
    unfold b bill U
    simp only [LinearMap.comp_apply]
    rw [(ha (x n) k p hp).tsum_eq_zero_add]
    simp only [pow_zero,one_apply_eq_self,hx,hy,pow_succ,mul_apply_eq_comp]
  have hu (n : ℕ) : (∑ i ∈ range n, size v.fixed k p (x i).val) + b (x n) ≤
      b (x 0) + ∑ i ∈ range n, b (f i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hi : b (x (n+1)) ≤ b (f n) + b (P (x n)) := by
        have hh := add_bill (T := U) ha k hp (f n) (P (x n))
        rwa [show f n = x (n+1) - P (x n) from rfl,sub_add_cancel] at hh
      rw [sum_range_succ,sum_range_succ]
      linarith only [hi,ih,ht n]
  refine summable_of_sum_range_le (fun _ => size_nonneg ..)
    (c := b (x 0) + ∑' n, b (f n)) fun n => ?_
  exact (le_add_of_nonneg_right (show 0 ≤ b (x n) from
    tsum_nonneg fun _ => size_nonneg ..)).trans ((hu n).trans
      (add_le_add le_rfl (hf.sum_le_tsum _ fun _ _ => tsum_nonneg fun _ => size_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
