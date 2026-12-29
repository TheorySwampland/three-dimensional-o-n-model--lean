module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Digit.Nil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Polynomial

/-! On each fixed stationary quotient, all translates of all tests
at a given energy are read by a common finite polynomial in the
lattice displacement. The coefficients are formal linear readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Rows

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap shiftMap_add)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {z : Frame s T d}
    (p : Rows z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "S" => shiftMap v.fixed v.homogeneous

private theorem forward (i : EnergyIndex v T d) (u : Site) (x : Test) (k j : ℕ) :
    (fwdDiff (1:ℕ))^[k] (fun n : ℕ => a.eval M (p.row i (linear (S (n • u)) x))) j =
      a.eval M (p.row i (((increment v u)^k) (linear (S (j • u)) x))) := by
  induction k generalizing j with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    have he : linear (S ((j+1) • u)) x - linear (S (j • u)) x =
        increment v u (linear (S (j • u)) x) := by
      rw [add_smul,one_smul,add_comm (j • u),shiftMap_add]
      apply Series.ext
      intro e
      rw [map_sub,term_linear,term_linear]
      rfl
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih,← map_sub,← map_sub,← map_sub,
      he,pow_succ,mul_apply_eq_comp]

def power (u : Site) (N k : ℕ) (i : EnergyIndex v T d) : Test →ₗ[R] R :=
  ∑ j ∈ range N, (C (Local.weight N k j) : R) •
    (p.row i).comp (linear (S (j • u)))

theorem power_apply (u : Site) (N k : ℕ) (i : EnergyIndex v T d) (x : Test) :
    a.eval M (p.power u N k i x) =
      Local.coefficient N (fun j => a.eval M (p.row i (linear (S (j • u)) x))) k := by
  simp only [power,Local.coefficient,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.comp_apply,map_sum,map_mul,c_eq_algebraMap,AlgHom.commutes]
  exact sum_congr rfl fun _ _ => (Algebra.smul_def _ _).symm

def Polynomial (u : Site) (N : ℕ) : Prop :=
  ∀ (i : EnergyIndex v T d) (x : Test) (n : ℕ),
    a.eval M (p.row i (linear (S (n • u)) x)) =
      ∑ k ∈ range N, (n:ℝ)^k • a.eval M (p.power u N k i x)

theorem polynomial (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T) (u : Site) :
    ∃ N : ℕ, 0 < N ∧ p.Polynomial a M u N := by
  obtain ⟨N,hN,hp⟩ := p.nil a M hT hd ho hi u
  refine ⟨N,hN,fun i x n => ?_⟩
  let f := fun j : ℕ => a.eval M (p.row i (linear (S (j • u)) x))
  have hz : (fwdDiff (1:ℕ))^[N] f = 0 := by
    funext j
    exact (p.forward a M i u x N j).trans (hp i _)
  exact (Local.expansion hz n).trans (sum_congr rfl fun k _ =>
    congrArg ((n:ℝ)^k • ·) (p.power_apply a M u N k i x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Rows
end
