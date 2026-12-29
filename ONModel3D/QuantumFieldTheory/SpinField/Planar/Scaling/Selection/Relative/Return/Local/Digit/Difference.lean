module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Bound.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Polynomial.Iterate

/-! Apply a fixed number of lattice differences before the left
energy coordinate. All site equations survive. Once the lower orders
have disappeared, the current scalar component is an ordinary
site-invariant reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Inner Outer Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Mark.Slice (move move_apply)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap)
open Raise (kernel)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}

def increment (v : Model Q Δ m A) (u : Site) :
    Module.End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (regular v.fixed)) :=
  linear (shiftMap v.fixed v.homogeneous u) - 1

theorem increment_embed (u : Site) (k : ℕ) (x : regular v.fixed) :
    ((increment v u (r := r))^k) (embed x) =
      embed (((shiftMap v.fixed v.homogeneous u - 1)^k) x) := by
  induction k with
  | zero => rw [pow_zero,pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ',pow_succ' _ k,mul_apply_eq_comp,mul_apply_eq_comp,ih]
    let y := ((shiftMap v.fixed v.homogeneous u - 1)^k) x
    change linear (shiftMap v.fixed v.homogeneous u) (embed y) - embed y =
      (embed (shiftMap v.fixed v.homogeneous u y - y) : Series (Fin r) _)
    rw [linear_embed]
    apply Series.ext
    intro e
    rw [map_sub,term_embed,term_embed,term_embed]
    split <;> simp

namespace Projection

variable {s : Setup v r} {he : Outer v} {z : Level s he d} (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

theorem site_difference (i : EnergyIndex v d) (u : Site) (k : ℕ) (w : Site)
    (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (p.row i (((increment v u)^k) (lift (kernel s w) x))) =
      a.eval M (p.row i (((increment v u)^k) x)) := by
  induction k generalizing w x with
  | zero =>
    rw [pow_zero]
    exact p.single_site a M w x i
  | succ k ih =>
    let D := increment (r := r) v u
    have h (y : Series (Fin r) (regular v.fixed)) :
        (D^(k+1)) y = (D^k) (linear (shiftMap v.fixed v.homogeneous u) y) - (D^k) y := by
      rw [pow_succ,mul_apply_eq_comp]
      exact map_sub (D^k) _ _
    rw [h,h,map_sub,map_sub,map_sub,map_sub,Raise.shifted_kernel,ih,ih]

local notation "B" => QuotientRing (Fin r) a.drift M

theorem leading_difference (L : Dual ℝ B) (i : EnergyIndex v d) (u : Site) (k : ℕ)
    (hl : ∀ j : Fin r, ∀ x : Series (Fin r) (regular v.fixed),
      move L (a.eval M (X j)) (a.eval M (p.row i (((increment v u)^k) x))) = 0)
    (x : Series (Fin r) (regular v.fixed)) :
    L (a.eval M (p.row i (((increment v u)^k) x))) =
      p.evaluatedDual a M L i (((shiftMap v.fixed v.homogeneous u - 1)^k) (term 0 x)) := by
  rw [evaluatedDual_apply,← increment_embed,← sub_eq_zero,← map_sub,← map_sub,← map_sub,← map_sub]
  obtain ⟨y,hy⟩ := remainder x
  rw [hy,map_sum,map_sum,map_sum,map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [map_smul,map_smul,smul_eq_mul,map_mul]
  exact hl j (y j)

theorem kill_difference (hd : d ≤ 3) (hi : Inner v) (L : Dual ℝ B)
    (i : EnergyIndex v d) (u : Site) (k : ℕ)
    (hl : ∀ j : Fin r, ∀ x : Series (Fin r) (regular v.fixed),
      move L (a.eval M (X j)) (a.eval M (p.row i (((increment v u)^k) x))) = 0) :
    ∃ N : ℕ, ∀ x : Series (Fin r) (regular v.fixed),
      L (a.eval M (p.row i (((increment v u)^N) x))) = 0 := by
  let S := shiftMap v.fixed v.homogeneous u - 1
  let W := (p.evaluatedDual a M L i).comp (S^k)
  have hw : Letter.Packet.Controlled W :=
    Raise.controlled_pow (v := v) (p.evaluatedDual_controlled a M hd hi L i) u k
  have he (w : Site) (x : regular v.fixed) : W (LocalTest.eliminate v.estimates w x) = W x := by
    have h := congrArg L (p.site_difference a M i u k w (embed x))
    rw [p.leading_difference a M L i u k hl,p.leading_difference a M L i u k hl,
      lift_initial,Raise.kernel_zero,initial] at h
    exact h
  obtain ⟨N,hN⟩ := Raise.power_zero v u W hw he
  refine ⟨k+N,fun x => ?_⟩
  rw [pow_add,mul_apply_eq_comp,p.leading_difference a M L i u k hl]
  have h0 (n : ℕ) : term 0 (((increment v u)^n) x) = (S^n) (term 0 x) := by
    induction n with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ',pow_succ' S,mul_apply_eq_comp,mul_apply_eq_comp]
      change term 0 (linear _ _ - ((increment v u)^n) x) = _
      rw [map_sub,term_linear,ih]
      rfl
  rw [h0]
  exact hN _

end Projection
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
