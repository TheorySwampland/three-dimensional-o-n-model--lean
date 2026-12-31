module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.Layer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Subtract the unique central magnetic coefficient before
passing to the outer wall. Only a position difference of
the point sensor is paid at the smaller radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Selection.Speed (spacing)
open QFTInfra.LatticeMaximalCorrelation (shift)
open QFTInfra.Foundation (Point)
open Insertion (Frame Entries Rate Edge SensorWall)
open Rigid.Special.WallFilter
open Rigid.Special.WallFilter.Lattice (pair)
open Rigid.Special.Source.Flux (position_cubic clip_cubic sites_add)
open Mesh.Grid.Cube (sites direction_unit)
open Selection.Observation.Estimate.Single (spin gain)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Real (exp)

variable {F : Frame} {ν : State} {u P K H L α C : ℝ} {U : Raw}
    {i j : Fin 3} {X : Observable}
open Rigid.Special.Source.Flux (layer_price layer_support speed speed_bound)
open Rigid.Special.Source.Insertion (point_bounded)
open Thermal.Exclusion.Wall.Prediction (Pin pin)
open Real Set
variable {v D B N : ℝ} {x : Point 2} {r : ℕ} {Y : Observable}

def decayCost (T : Rate ν) (u v : ℝ) :=
  T.K * 128^T.E.α * v^(-T.β) * (u/v)^T.E.α

theorem decayCost_pos (T : Rate ν) (hu : 0 < u) (hv : 0 < v) :
    0 < decayCost T u v := by
  have := T.positive
  unfold decayCost
  positivity

theorem Slab.bare (T : Rate F.ν) (h : Slab F u T.E.α X L)
    (ht : 0 ≤ F.t) (hu : 128 ≤ u*exp F.t) (hv : v ∈ Ioc (0:ℝ) 1)
    (hl : 1 ≤ v*exp F.t) (hc : 64*(T.E.c:ℝ)*u ≤ v) :
    prediction (X * F.bare - Count.beta F.ν X • F.bare) ⌊v*exp F.t⌋₊ ≤
      L * decayCost T u v := by
  obtain ⟨hw,hg⟩ := Count.outer_gain T.E (exp_pos _) hu hv.1 hl hc
  have hr : 4096 * core F u ≤ ⌊v*exp F.t⌋₊ := by
    exact (Nat.le_mul_of_pos_left _ (by have := T.E.size; omega : 0 < T.E.c)).trans hw
  let R := ⌊v*exp F.t⌋₊
  have he : X * F.bare - Count.beta F.ν X • F.bare =
      (amp F.ν F.t)⁻¹ • (Count.mark X 0 - Count.beta F.ν X • spin 0) := by
    funext σ
    simp only [Frame.bare,Count.mark,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
    ring
  have hi := amp_pos F.ν F.t
  have hL := h.localize.nonneg
  have hr' := T.positive
  have hv' := hv.1
  rw [he,prediction_smul,abs_of_pos (inv_pos.mpr hi)]
  refine (mul_le_mul_of_nonneg_left (h.localize.outer R hr 0) (inv_pos.mpr hi).le).trans ?_
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left (T.magnetic _ ht _ hv hl) hL)
    hg (Real.rpow_nonneg (by positivity) _) (by positivity)
  refine (mul_le_mul_of_nonneg_left hp (inv_pos.mpr hi).le).trans_eq ?_
  unfold decayCost
  field_simp

theorem Slab.smooth (T : Rate F.ν) (h : Slab F u T.E.α X L)
    (ht : 0 ≤ F.t) (hu : 128 ≤ u*exp F.t) (hv : v ∈ Ioc (0:ℝ) 1)
    (hl : 1 ≤ v*exp F.t) (hc : 64*(T.E.c:ℝ)*u ≤ v) (hρ : 0 < F.ρ)
    (ho : F.Covers x (box (core F u)))
    (he : prediction (F.point x-F.bare) (core F u) ≤ B)
    (ha : prediction (F.point x-F.bare) ⌊v*exp F.t⌋₊ ≤ D*B) :
    prediction (X * F.point x - Count.beta F.ν X • F.point x) ⌊v*exp F.t⌋₊ ≤
      L * (decayCost T u v + (1+D)*B) := by
  let Y := F.point x-F.bare
  let c := Count.beta F.ν X
  let R := ⌊v*exp F.t⌋₊
  have hw := (Count.outer_gain T.E (exp_pos _) hu hv.1 hl hc).1
  have hr : 4096 * core F u ≤ R :=
    (Nat.le_mul_of_pos_left _ (by have := T.E.size; omega : 0 < T.E.c)).trans hw
  have hy : IsBoundedObservable Y := (point_bounded hρ _).sub F.bare_bounded
  have hs : DependsOn Y (box (core F u) : Set Site) :=
    fun _ _ e => congrArg₂ (· - ·) (Frame.point_support hρ ho e) (F.bare_support _ e)
  have hX := h.localize.scalar.bounded
  have hL := h.localize.nonneg
  have h₁ := h.bare T ht hu hv hl hc
  have h₂ := (h.product hr hy hs).trans (mul_le_mul_of_nonneg_left he hL)
  have h₃ : prediction (c • Y) R ≤ L*(D*B) := by
    rw [prediction_smul]
    exact mul_le_mul h.localize.bound ha (prediction_nonneg ..) hL
  have hz : X * F.point x - c • F.point x =
      (X * F.bare - c • F.bare) + (X * Y - c • Y) := by
    unfold Y
    rw [mul_sub,smul_sub]
    abel
  rw [hz]
  have h₄ := Selection.Observation.Estimate.Discrete.Change.predict_sub (hX.mul hy) (hy.smul c) R
  exact (prediction_add_le ((hX.mul F.bare_bounded).sub (F.bare_bounded.smul c))
    ((hX.mul hy).sub (hy.smul c)) R).trans ((add_le_add h₁
      (h₄.trans (add_le_add h₂ h₃))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
