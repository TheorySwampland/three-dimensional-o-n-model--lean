module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Mixed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The self-pair has the full sixth power, including the errors
made by cutting both arguments. Hence a silent direction gives a
summable potential with zero total covariance and a finite second
spatial moment. -/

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

open Meet.Restart.Layer (shiftMap_apply)
open NonGaussian (betaChi)
open Low (Setup)

theorem square_far {g : regular v.fixed} {C : ℝ} (hc : Energy v g C)
    (N : ℕ) (i : Site) (hi : (Model.ball N).val + (Model.ball N).val < ‖i‖) :
    |pair v g g i| ≤ (C^2+2*price v g 6*‖g.val‖) / ((N:ℝ)+1)^6 := by
  obtain ⟨k,hk,hk'⟩ := hc.2 N
  have h1 : |pair v (partialSum v g N) (partialSum v g N) i| ≤
      C / ((N:ℝ)+1)^3 * (C / ((N:ℝ)+1)^3) := by
    rw [pair,shiftMap_apply,hk]
    exact (paired v k k i hi).trans (mul_self_le_mul_self (norm_nonneg _) hk')
  have h2 := mul_le_mul_of_nonneg_right (partial_norm v g N)
    (div_nonneg (price_nonneg v g 6) (by positivity : 0 ≤ ((N:ℝ)+1)^6))
  refine (left_tail v g g i N 6).trans <| le_trans (add_le_add_left
    ((right_tail v (partialSum v g N) g i N 6).trans (add_le_add h1 h2)) _) ?_
  exact le_of_eq (by rw [div_mul_div_comm,← pow_add]; ring)

theorem sixth {g : regular v.fixed} {C : ℝ} (hc : Energy v g C) :
    ∃ D ≥ (0:ℝ), ∀ i, |pair v g g i| ≤ D / (1+‖i‖)^6 := by
  have hP := price_nonneg v g 6
  let b := C^2 + 2 * price v g 6 * ‖g.val‖
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨(‖g.val‖^2+b)*32^6,by positivity,fun i => ?_⟩
  have h : |pair v g g i| ≤ ‖g.val‖^2 * 1 := by rw [mul_one,sq]; exact rough ..
  have hu : Orbit.weight 6 0 * (1:ℝ) = 1 := by norm_num [Orbit.weight]
  simpa only [hu,mul_one] using combine (n := 0) (i := i) 6
    (sq_nonneg _) hb zero_le_one h (fun N _ hi => by
      rw [hu,mul_one]
      exact square_far v hc N i hi)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {r : ℕ}

theorem zero_frequency (s : Setup v r) (u : Fin r → ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (hz : s.Silent u) :
    s.Vanishes u ∧ ∃ D ≥ (0:ℝ), ∀ i, |pair v (s.potential u) (s.potential u) i| ≤
      D / (1+‖i‖)^6 := by
  obtain ⟨C,hc⟩ := radial_energy v s u hν hS hp hQ he
  obtain ⟨D,hD,hd⟩ := susceptibility v hν hS hp hQ (s.symmetric u) hc
  exact ⟨s.total u hD hd hz,sixth v hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
