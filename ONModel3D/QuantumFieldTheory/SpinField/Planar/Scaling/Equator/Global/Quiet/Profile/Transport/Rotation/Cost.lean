module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Rotation.Outer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single set of constants for all holes. The point may
occupy any place in the smoothing ball around the lattice
origin, including a point between adjacent sites. -/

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

structure Costs (ν : State) where
  rate : Rate ν
  H : ℝ
  edge_pos : 0 < H
  edge : Edge H
  C : ℝ
  pin_pos : 0 < C
  pinned : Pin C
  N : ℝ
  B : ℝ
  sensor : SensorWall ν N B
  A : ℝ
  threshold : ℕ
  positive : 0 < A
  shift_price : ∀ {l r : ℕ} {Y : Observable}, threshold ≤ l → 16*l ≤ r →
    IsBoundedObservable Y → DependsOn Y (box l : Set Site) → prediction Y r ≤ A*prediction Y l

theorem costs (hν : IsFreeBoundaryState betaChi ν) : Nonempty (Costs ν) := by
  obtain ⟨T⟩ := Insertion.rate hν
  obtain ⟨H,hH,he⟩ := Insertion.edge
  obtain ⟨C,hC,hc⟩ := pin Current.bounded_twist
  obtain ⟨N,B,hs⟩ := Insertion.sensor_wall hν
  obtain ⟨A,hA,ha⟩ := Linear.shift_price
  obtain ⟨l,hl⟩ := eventually_atTop.mp ha
  refine ⟨⟨T,H,hH,he,C,hC,hc,N,B,hs,A,l,hA,?_⟩⟩
  intro l' r Y h₁ h₂ hy ht
  have h := hl l' h₁ h₂ (Displacement.origin_mem _) hy ht
  rwa [QFTInfra.LatticeMaximalCorrelation.shift_zero] at h

structure Place (F : Frame) (u : ℝ) (c : Costs F.ν) : Prop where
  time : 0 ≤ F.t
  aperture : u ∈ Ioc (0:ℝ) 1
  fine : 128 ≤ u*exp F.t
  smooth : 0 < F.ρ
  length : 1 ≤ F.ρ*exp F.t
  small : 2*c.N*F.ρ ≤ u
  square : F.ρ ≤ u^2
  threshold : c.threshold ≤ core F u

variable {c : Costs F.ν}

theorem Place.gap (h : Place F u c) (hx : ‖x‖ ≤ F.ρ) :
    F.Covers x (box (core F u)) ∧
      prediction (F.point x-F.bare) (core F u) ≤ 2*c.B*u^(1/4:ℝ) ∧
      prediction (F.point x) (core F u) ≤ c.B*u^(-(3/4:ℝ)) := by
  have hρ := h.smooth
  have hu := h.aperture.1
  obtain ⟨ha,hb,hd⟩ := c.sensor.compare (F := F) rfl h.time hρ
    (by positivity : 0 < 2*F.ρ) (by linarith only [h.length]) h.aperture
    (by linarith only [h.small]) (by linarith only [hx] : ‖x‖+F.ρ ≤ 2*F.ρ)
  refine ⟨ha,hb.trans ?_,hd⟩
  have hi : 2*F.ρ/u ≤ 2*u := (div_le_iff₀ hu).mpr (by linarith only [h.square])
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi c.sensor.positive.le)
    (Real.rpow_nonneg hu.le _)).trans_eq ?_
  rw [show c.B*(2*u) = 2*c.B*u by ring,mul_assoc (2*c.B) u,show u * u^(-(3/4:ℝ)) = u^(1:ℝ)*u^(-(3/4:ℝ)) by rw [Real.rpow_one],
    ← Real.rpow_add hu]
  norm_num

def Costs.remainder (c : Costs ν) (u v : ℝ) :=
  decayCost c.rate u v + (1+c.A)*(2*c.B*u^(1/4:ℝ))

theorem Slab.transfer (h : Slab F u c.rate.E.α X L) (hp : Place F u c)
    (hv : v ∈ Ioc (0:ℝ) 1) (hc : 64*(c.rate.E.c:ℝ)*u ≤ v) (hx : ‖x‖ ≤ F.ρ) :
    prediction (X * F.point x - Count.beta F.ν X • F.point x) ⌊v*exp F.t⌋₊ ≤
      L * c.remainder u v := by
  obtain ⟨ho,he,_⟩ := hp.gap hx
  have hm := c.rate.E.size
  have ht : u ≤ v := by
    have h₁ : (16:ℝ) ≤ c.rate.E.c := by exact_mod_cast hm
    linarith only [hc,mul_le_mul_of_nonneg_right h₁ hp.aperture.1.le,hp.aperture.1]
  have hl : 1 ≤ v*exp F.t := (show 1 ≤ u*exp F.t by linarith only [hp.fine]).trans
    (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
  have hr := (Count.outer_gain c.rate.E (exp_pos _) hp.fine hv.1 hl hc).1
  have hr' : 16 * core F u ≤ ⌊v*exp F.t⌋₊ :=
    (by unfold core; omega : 16 * core F u ≤ 4096 * Count.inner (exp F.t) u).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0 < c.rate.E.c)).trans hr)
  have hy := (point_bounded hp.smooth x).sub F.bare_bounded
  have hs : DependsOn (F.point x - F.bare) (box (core F u) : Set Site) :=
    fun _ _ e => congrArg₂ (· - ·) (Frame.point_support hp.smooth ho e) (F.bare_support _ e)
  exact h.smooth c.rate hp.time hp.fine hv hl hc hp.smooth ho he
    ((c.shift_price hp.threshold hr' hy hs).trans (mul_le_mul_of_nonneg_left he c.positive.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
