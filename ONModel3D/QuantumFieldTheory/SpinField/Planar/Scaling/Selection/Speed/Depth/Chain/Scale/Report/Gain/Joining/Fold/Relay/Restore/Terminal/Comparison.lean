module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Reinsert
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A normalized letter on the original model and the real template on the very same reporting ring. The error is controlled both by the reported charge and by the independent local wall prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Block (region)
open Recovery.Layer.Band.Tree (combine iterate)
open TreeJet (Model Kernel Measured)
open TreeJet.Replace (relocate)
open TreeJet.Thick (forecast)
open TreeJet.Elevation (height)

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Sensor A 0 L} {S : Finset Site} {Q : Model (↥S → A)}
    {W : Kernel (↥S → A) J} {V : Kernel (↥S → A) I}
    {F G X : Observable} {z : Site} {U : Finset Site} {H : ℝ}

structure Comparison (P : Sensor A 0 L) (Q : Model (↥S → A)) (W : Kernel (↥S → A) J)
    (y : Site) (d : ℕ) (f g : J → ℝ) (B η : ℝ) : Prop where
  upper : ∀ o, |f o| ≤ B
  charge : ∑ o, Q.charge W o * |f o - g o| ≤ η
  cube : prediction (W.shifted P y f - W.shifted P y g) d ≤ η

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem Comparison.enlarge {f g : J → ℝ} (h : Comparison P Q W y d f g B η)
    (hb : B ≤ C) (he : η ≤ H) : Comparison P Q W y d f g C H :=
  ⟨fun o => (h.upper o).trans hb,h.charge.trans he,h.cube.trans he⟩

variable {T : Channel (width m) A} {hc : Meet.Mixing.Interior T}
local notation "t" => TreeJet.Layout.diameter ρ a
local notation "wall" => (t * width L)
local notation "ring" => TreeJet.Layout.sensor m N ρ j a
local notation "inside" => TreeJet.Layout.central m N ρ j a
local notation "step" => height L t

theorem compare (b : Ready hν hc P N j ρ B η) (hq : Measured P ν Q)
    (h : Layout.Placed m N j t a.1) (e : TreeJet.Entry.support T ring ⊆ S)
    (hy : dist (center 0 L a.1) y ≤ 10*(width L:ℝ))
    (hz : Enclosed L step z inside) (hz' : Enclosed L step y inside) (hx : z-y ∈ box wall)
    (hv : V.Uses ↑inside) (f : I → ℝ) (he : V.value P f = relocate z X)
    (hX : IsBoundedObservable X)
    (hf : Test (predict step X) C) (hC : 0 < C)
    (hg : Test (predict step (trueLeg hν q (y-z) a.2.2)) B)
    (hs : Cube.Good step (predict step X - predict step (trueLeg hν q (y-z) a.2.2)) M)
    (hm : 0 ≤ M)
    (hcost : Cube.Cost ν H) (hH : 0 ≤ H) (hh : TreeJet.Replace.Cost K) (hK : 0 ≤ K) :
    let W := TreeJet.Entry.sample T ring e
    Comparison P Q W y wall (Q.average W V f) (reading hν P e q y) C
      (H*M + ((C+B)*exp (-((j:ℝ)^2)) + K*M)) := by
  intro W
  have hw : W.Uses (inside : Set Site)ᶜ := TreeJet.Entry.report_uses hc e
  have hp : ∀ o, 0 < Q.charge W o := TreeJet.Entry.sample_positive P Q e
  have h₀ : Q.average W V f = forecast ν (atWall W P y) (relocate (z-y) (predict step X)) :=
    observed hν hq hw hv hp f he hz hX y
  have h₁ : reading hν P e q y =
      forecast ν (atWall W P y) (relocate (z-y) (predict step (trueLeg hν q (y-z) a.2.2))) :=
    true_forecast hν P hw hz hz' q a.2.2
  have hn : 1 ≤ step := le_trans (by decide : 1 ≤ 2) (strength (large h) _)
  have hd : 2 * step ≤ wall := by
    rw [height,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [h₀,h₁]
  have hB := b.large
  refine ⟨TreeJet.Thick.forecast_bound ν (wall_test W P y)
    (fun o σ => W.obs_nonneg P o _) (hf.comp (StatisticalMechanics.continuous_shift _).measurable)
    hC,?_,?_⟩
  · exact (contraction hν hq W y hcost hH hn hf hg hm hs (z-y)).trans
      (le_add_of_nonneg_right (by positivity))
  exact (reinsert_sub b h e hy hz hn hd hx hf hg hC hs hm hh hK).trans
    (le_add_of_nonneg_left (mul_nonneg hH hm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
