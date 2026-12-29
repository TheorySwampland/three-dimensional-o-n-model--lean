module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Susceptibility.Space
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! At the two separated balls the centered even test pays
one power and the potential pays three. The layer price on
the test is fixed before summing over the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Meet.Restart.Layer (shiftMap shiftMap_apply)
open NonGaussian (betaChi)

private theorem mixed_price {a b C P X : ℝ} (ha : 1 ≤ a) (hb : 0 < b)
    (hC : 0 ≤ C) (hP : 0 ≤ P) (hX : 0 ≤ X) :
    a/b*(2*X)*(C/b^3) + 2*X*(P/b^4) ≤ 2*(C+P)*(a^4*X)/b^4 := by
  have hu : a ≤ a^4 := by simpa only [pow_one] using
    (pow_le_pow_right₀ ha (show 1 ≤ 4 by decide))
  have hv : 1 ≤ a^4 := one_le_pow₀ ha
  calc
    _ = 2*(C*a+P)*X/b^4 := by ring
    _ ≤ 2*(C*a^4+P*a^4)*X/b^4 := by
      gcongr
      exact le_mul_of_one_le_right hP hv
    _ = _ := by ring

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem mixed_far (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {g : regular v.fixed} {C : ℝ} (hg : g ∈ v.U.Sym v.fixed) (hc : Energy v g C)
    {x : regular v.fixed} {n N : ℕ} (hx : Localized n x) (hn : n ≤ N)
    (i : Site) (hi : (Model.ball N).val + (Model.ball N).val < ‖i‖) :
    |pair v x g i| ≤ 2 * (C+price v g 4) * (Orbit.weight 4 n * ‖x.val‖) / ((N:ℝ)+1)^4 := by
  have he : pair v x g i = pair v (centered v x) g i := (centered_pair v hg x i).symm
  rw [he]
  obtain ⟨f,hf,hf'⟩ := inflate v hν hS hp hQ hn x hx
  obtain ⟨k,hk,hk'⟩ := hc.2 N
  refine (right_tail v (centered v x) g i N 4).trans (le_trans (add_le_add ?_ ?_)
    (mixed_price (show 1 ≤ (n:ℝ)+1 by simp) (by positivity : 0 < (N:ℝ)+1)
      hc.1 (price_nonneg v g 4) (norm_nonneg x.val)))
  · rw [pair,shiftMap_apply,hf,hk]
    exact (paired v f k i hi).trans (mul_le_mul hf' hk' (norm_nonneg _) (by positivity))
  exact mul_le_mul_of_nonneg_right (centered_norm v x)
    (div_nonneg (price_nonneg v g 4) (by positivity))

theorem susceptibility (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {g : regular v.fixed} {C : ℝ} (hg : g ∈ v.U.Sym v.fixed) (hc : Energy v g C) :
    ∃ D, Susceptibility.Reads v.homogeneous g D ∧ Controlled D := by
  have hn := price_nonneg v g 4
  have hb : 0 ≤ 2*(C+price v g 4) := mul_nonneg (by norm_num) (add_nonneg hc.1 hn)
  refine Susceptibility.reads v.homogeneous g (show (3:ℝ)<4 by norm_num)
    (show 0 ≤ (‖g.val‖ + 2*(C+price v g 4))*32^4 by positivity) 4 ?_
  intro f n i
  have h := combine (n := n) (i := i) 4 (norm_nonneg g.val) hb (norm_nonneg (piece f n).val)
    ((rough v (piece f n) g i).trans_eq (mul_comm ..))
    (fun _ hN => mixed_far v hν hS hp hQ hg hc (piece_local f n) hN i)
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat]
  exact h.trans_eq (by rw [div_eq_mul_inv,mul_right_comm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
