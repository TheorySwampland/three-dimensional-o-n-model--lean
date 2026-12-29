module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Scalar.Finite

/-! A single difference order suffices for every component of a
given moving energy level in the stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Mark.Slice (Order move order_zero order_move order_top)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}
    (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "B" => QuotientRing (Fin r) a.drift M
local notation "Test" => Series (Fin r) (regular v.fixed)

theorem nil_component (hd : d ≤ 3) (hi : Inner v) (i : EnergyIndex v d) (u : Site)
    (n : ℕ) (L : Dual ℝ B) (hl : Order (a.eval M) n L) :
    ∃ k : ℕ, ∀ x : Test, L (a.eval M (p.row i (((increment v u)^k) x))) = 0 := by
  induction n generalizing L with
  | zero => exact ⟨0,fun _ => order_zero _ hl _⟩
  | succ n ih =>
    have hw (j : Fin r) : Order (a.eval M) n (move L (a.eval M (X j))) :=
      order_move (a.eval M) hl (constantCoeff_X _)
    choose k hk using fun j => ih _ (hw j)
    refine p.kill_difference a M hd hi L i u (univ.sup k) fun j x => ?_
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (le_sup (f := k) (mem_univ j))
    rw [ht,pow_add,mul_apply_eq_comp]
    exact hk j _

theorem nil (hd : d ≤ 3) (hi : Inner v) (u : Site) :
    ∃ k : ℕ, 0 < k ∧ ∀ (i : EnergyIndex v d) (x : Test),
      a.eval M (p.row i (((increment v u)^k) x)) = 0 := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let b := Module.finBasis ℝ B
  let I := EnergyIndex v d × Fin (Module.finrank ℝ B)
  choose k hk using fun ij : I =>
    p.nil_component a M hd hi ij.1 u (M+1) (b.coord ij.2)
      (order_top (a.eval M) (a.eval_tail M) _)
  refine ⟨univ.sup k + 1,Nat.succ_pos _,fun i x => ?_⟩
  apply b.ext_elem
  intro j
  rw [map_zero,Finsupp.zero_apply]
  have hl : k (i,j) ≤ univ.sup k + 1 :=
    Nat.le_succ_of_le (le_sup (f := k) (mem_univ (i,j)))
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hl
  rw [ht,pow_add,mul_apply_eq_comp]
  exact hk (i,j) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
