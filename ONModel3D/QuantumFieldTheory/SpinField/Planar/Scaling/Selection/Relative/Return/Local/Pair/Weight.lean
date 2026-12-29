module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In the finite conditional covariance approximation every moving
increment is supported at displacements of at most linear size.
All spatial polynomial weights therefore fit in its rapid tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair

open Critical Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation
open Meet.Restart.Layer (shiftMap)
open Letter.Packet.Field
open Letter.Period.Local.Control (size_smul)
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}

private theorem radius (x : Site) (n : ℕ) (h : x ∈ box (combine (n+1) m)) (k : ℕ) :
    (1+‖x‖)^k ≤ ((width m:ℝ)+m+1)^k * Orbit.weight k n := by
  have hx := Critical.mem_box_norm.mp h
  rw [combine,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hx
  unfold Orbit.weight
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ k
  nlinarith only [hx,Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) m]

private theorem weighted_small {U : ℕ → Site → regular v.fixed}
    (hz : ∀ n x, x ∉ box (combine n m) → U n x = 0)
    (hc : ∀ x : ℕ → Site, Small (fun n => U (n+1) (x n) - U n (x n)))
    (k : ℕ) (x : ℕ → Site) :
    Small (fun n => (1+‖x n‖)^k • U (n+1) (x n) -
      (1+‖x n‖)^k • U n (x n)) := by
  intro p hp d
  refine Summable.of_nonneg_of_le (fun _ =>
    mul_nonneg (zero_le_one.trans (weight_one ..)) (moment_nonneg ..)) ?_
    ((hc x p hp (d+k)).mul_left (((width m:ℝ)+m+1)^k))
  intro n
  dsimp only
  erw [← smul_sub ((1+‖x n‖)^k) (U (n+1) (x n)) (U n (x n)),moment_smul,
    Real.norm_of_nonneg (by positivity)]
  by_cases h : x n ∈ box (combine (n+1) m)
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (radius _ _ h k) (moment_nonneg ..)) (zero_le_one.trans (weight_one ..))).trans_eq ?_
    unfold Orbit.weight
    rw [pow_add]
    ring
  have hi : U (n+1) (x n) - U n (x n) = 0 := increment_zero hz _ _ h
  rw [hi,moment_zero]
  simp

theorem weighted (s : Low.Setup v r) (f g : regular v.fixed)
    (d : Fin r →₀ ℕ) (k l p : ℕ) (hp : 2 ≤ p) :
    Summable fun x : Site => (1+‖x‖)^k * Moment.size v.fixed l p
      (covariance (s.dynamics.T s.dynamics.potential)
        f (shiftMap v.fixed v.homogeneous x g) d).val := by
  let h := fun i => term i s.dynamics.potential
  have h₀ : h 0 = 0 := s.dynamics.initial
  let U := point v.estimates v.homogeneous h₀ f g d
  let F := fun x => covariance (s.dynamics.T s.dynamics.potential)
    f (shiftMap v.fixed v.homogeneous x g) d
  let c := fun x : Site => (1+‖x‖)^k
  have hz (n x) (hx : x ∉ box (combine n m)) : U n x = 0 := by
    unfold U
    rw [point,ite_eq_right hx]
  have hc : ∀ x : ℕ → Site, Small (fun n => U (n+1) (x n) - U n (x n)) :=
    point_changes v.screen v.homogeneous h₀ f g d
  have ht (x) : Tendsto (fun n => (c x • U n x).val) atTop (𝓝 (c x • F x).val) :=
    (point_limit v.screen v.homogeneous (h₀ := h₀)
      (s.dynamics.posterior s.dynamics.potential s.dynamics.initial).approaches
      f g d x).const_smul (c x)
  have hu := (Variation.series (fun n x => c x • U n x) (fun x => c x • F x)
    (fun n x => (point_supported v.estimates v.homogeneous h₀ f g d n x).smul (c x))
    (fun n x hx => by rw [hz n x hx,smul_zero])
    (weighted_small (v := v) hz hc k) ht).1 l p hp
  refine hu.congr fun x => ?_
  rw [size_smul,Real.norm_of_nonneg (by unfold c; positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Pair
end
