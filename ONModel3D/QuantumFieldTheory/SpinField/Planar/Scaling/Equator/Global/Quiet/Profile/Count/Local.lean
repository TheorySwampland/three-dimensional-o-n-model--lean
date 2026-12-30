module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Count.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Source
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Ring

/-! A separated product of a scalar insertion and a central spin
is paid for by the scalar's local prediction. The bound controls
the coefficient and the subtracted prediction on every larger wall. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count

open NonGaussian Stress.Fixed
open Window.Ramp.Budget.Plan.Scale
open Selection.Observation.Estimate
open Single (spin gain)
open Thermal.Exclusion.Wall.Prediction (pin)
open QFTInfra.LatticeMaximalCorrelation (shift)

structure Local (ν : State) (α : ℝ) (l : ℕ) (X : Observable) (L : ℝ) : Prop where
  scalar : IsScalarProbe X
  support : DependsOn X (box l : Set Site)
  bound : |beta ν X| ≤ L
  outer : ∀ R ≥ l, ∀ i, prediction (mark X i - beta ν X • spin i) R ≤
    L * leg ν R * gain α l R

variable {ν : State} {α C L : ℝ} {l r : ℕ} {X : Observable} {z : Site}

theorem Local.nonneg (h : Local ν α l X L) : 0 ≤ L := (abs_nonneg _).trans h.bound

theorem Local.mono (h : Local ν α l X L) {D : ℝ} (hd : L ≤ D) :
    Local ν α l X D := by
  refine ⟨h.scalar,h.support,h.bound.trans hd,fun R hr i => (h.outer R hr i).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (Real.sqrt_nonneg _))
    (Real.rpow_nonneg (by positivity) _)

theorem local_shift (_hr : 1 ≤ r) (hz : z ∈ box (2048*r))
    (hs : DependsOn X (box r : Set Site)) :
    DependsOn (shift z X) (box (4096*r) : Set Site) := by
  intro σ τ he
  exact hs fun i hi => he _ (Critical.Cut.box_subset (by omega : 2048*r + r ≤ 4096*r)
    (Construction.Displacement.add_mem hz hi))

theorem scalar_shift (hr : 1 ≤ r) (hz : z ∈ box (2048*r))
    (hs : DependsOn X (box r : Set Site)) (hX : IsScalarProbe X) :
    IsScalarProbe (shift z X) := by
  refine ⟨hX.bounded.translate z,⟨_,local_shift hr hz hs⟩,?_⟩
  intro O σ τ he
  exact hX.orthogonal O (StatisticalMechanics.shift z σ) (StatisticalMechanics.shift z τ)
    (fun i => he (z+i))

theorem Axis.local_bound (a : Axis ν α C) (hl : 1 ≤ l) (hL : 0 ≤ L) (hX : IsScalarProbe X)
    (hs : DependsOn X (box l : Set Site)) (hp : ∀ i, prediction (mark X i) l ≤ L * leg ν l) :
    Local ν α l X (C*L) :=
  ⟨hX,hs,(a.marked hl hL hX hs hp).2.1,(a.marked hl hL hX hs hp).2.2⟩

theorem Axis.shifted (a : Axis ν α C) :
    ∃ B > (0:ℝ), ∀ {r : ℕ} {z : Site} {X : Observable}, 1 ≤ r →
      z ∈ box (2048*r) → 20*(r:ℝ) < ‖z‖ → IsScalarProbe X →
      DependsOn X (box r : Set Site) →
      Local ν α (4096*r) (shift z X) (B * prediction X r) := by
  obtain ⟨δ,D,g⟩ := growth_of_contact a.free Current.bounded_twist (Current.Twist.contact_bounds a.free)
  obtain ⟨H,hH,hp⟩ := pin Current.bounded_twist
  obtain ⟨B,hB,h⟩ := Discrete.Common.leg_estimate a.free hH hp
  have hd := g.constant_pos
  have hc := a.positive
  refine ⟨C*(B*Real.sqrt D),by positivity,?_⟩
  intro r z X hr hz hs hx hX
  have hn := prediction_nonneg X r
  rw [mul_assoc C]
  refine a.local_bound (by omega) (by positivity) (scalar_shift hr hz hX hx)
    (local_shift hr hz hX) fun i => ?_
  have ht := h hr hz hs hx.bounded hX i
  exact ht.trans ((mul_le_mul_of_nonneg_left (Single.magnet_le_leg g (by omega : 1 ≤ 4096*r))
    (mul_nonneg hB.le hn)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Count
