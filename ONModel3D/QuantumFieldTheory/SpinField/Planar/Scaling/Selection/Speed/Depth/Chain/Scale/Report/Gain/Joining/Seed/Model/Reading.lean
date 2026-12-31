module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Radius
import Mathlib.Tactic.Positivity

/-! Use the finite-box readings on the exact private experiment.
The intermediate radii repeat a reading and pay no change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory StatisticalMechanics NonGaussian Filter Carrier Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine)
open Joining.Experiment (Family)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
variable {ι A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {m : ℕ} {κ : ℝ} {f : Family ι A ν m}
    {l : Filter ι}
namespace Model

variable [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Balance.Book (Word A m) U} (y : Model f κ) (t : Balance.Track A ρ J b G)
    {j : ι} {v : Site} {R : ℕ}

open Real (exp)
open Stress.Fixed.Construction.Mesh.Root
variable {H d C D M : ℝ} {B : ℕ → ℝ} {k start j' : ℕ}

private theorem room (m R : ℕ) : m + R ≤ combine R m := by
  have h := Nat.mul_le_mul_left R (Block.width_pos m)
  unfold combine
  omega

private theorem field_P (h : Extract.Plane (f.rows j) (y.P j) v R) :
    (y.field t h).P = y.P j := rfl

private theorem field_ν (h : Extract.Plane (f.rows j) (y.P j) v R) :
    (y.field t h).ν = ν := rfl

private theorem field_bound (h : Extract.Plane (f.rows j) (y.P j) v R) (a : Word A m) :
    Real.exp ((y.field t h).W 0 a) ∈ Set.Icc (1/2:ℝ) (3/2) :=
  Extract.exp_bound (f.prices j) (v+0) a

set_option maxHeartbeats 900000 in
theorem initial (hc : y.Covers l) (hd : y.Density t l C) (hs : y.Smooth l B)
    (hk : 1 ≤ k) (hu : Energy.Opening ν κ B k C M) (v : Site) :
    ∀ᶠ i in l, lpNorm ((y.trial t i).energy v 9) k (y.trial t i).μ.toMeasure ≤
      1+(box m).card*M := by
  filter_upwards [hc v 24,hd v 24 6 (by decide),hd v 24 2 (by decide),hd v 24 3 (by decide),hs]
    with i hi h₆ h₂ h₃ hB
  have hh := room m 24
  have hr := y.realizes t hi (n := 0) (ℓ := 3) le_rfl (by decide) (by
    rw [show combine 0 m = m by simp [combine]]
    omega)
  rw [show (9:ℕ) = 3*3 by decide]
  refine Energy.first (y.field t hi) hk hr (y.field_bound t hi) ?_
  rw [y.field_P t hi,y.field_ν t hi]
  exact hu (μ := (y.field t hi).joint.toMeasure) (m := m) (y.reported i) (by omega) hB.1 hB.2 (h₆ hi) (h₂ hi) (h₃ hi)

theorem radii (hc : y.Covers l) (hd : y.Density t l C) (hs : y.Smooth l B)
    (h : y.Screen t l start j' H d) (hH : 0 ≤ H) (hk : 1 ≤ k)
    (hu : Energy.Opening ν κ B k C M) (hp : Energy.Prices ν κ k C H d D) :
    Energy.Radii l (y.trial t) k (d/4/k) (1+(box m).card*M) ((box m).card*D) := by
  refine ⟨?_,?_,y.initial t hc hd hs hk hu,?_⟩
  · intro i v r hr
    funext x
    change Reading.value (f.volume t i) (y.P i) (Extract.logWeight (f.prices i)) v r x = 0
    exact ite_eq_right (not_le.mpr hr)
  · intro i v r hr
    funext x
    change Reading.value (f.volume t i) (y.P i) (Extract.logWeight (f.prices i)) v r x =
      Reading.value (f.volume t i) (y.P i) (Extract.logWeight (f.prices i)) v (3*(r/3)) x
    rw [Reading.value,Reading.value,ite_eq_left hr,ite_eq_left (show 9 ≤ 3*(r/3) by omega),
      show 3*(r/3)/3 = r/3 by omega]
  intro v ℓ hℓ
  filter_upwards [hc v (8*(ℓ+1)),hd v (8*(ℓ+1)) (ℓ+1) (by omega),
    h.local_pin v (ℓ+1) (by omega)] with i hi hw ht
  have hh := room m (8*(ℓ+1))
  have hz : combine 0 m = m := by simp [combine]
  have hn : m+(ℓ+1) ≤ combine (8*(ℓ+1)) m := by omega
  have hr := y.realizes t hi hℓ (n := 0) (by omega) (by omega)
  have hu := y.realizes t hi (ℓ := ℓ+1) (n := 0) (by omega) (by omega) (by omega)
  rw [mul_assoc]
  refine Energy.measured_step (y.field t hi) hk hr hu ?_
  have hs := ((ht hi).prices (by positivity) (y.reported i) (y.field t hi).stationary
    (by omega) hn 0).2
  exact hp (y.reported i) (by omega) hn (hw hi) hs

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
