module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Inner
import Mathlib.Tactic.Positivity

/-! A repeated signal carries no new information. This task may
be retained as an explicit first issue even when the sensor has no
private grades. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open MeasureTheory
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics

namespace Spot

variable (q : Spot L s.length) (σ : Sensor L) (b : U → B)
    [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    (w : Weight L.region (L.State B U))

open MeasureTheory
open Frontier.Letter.Physical (Inner rimCost)
variable {R : Finset Site} {θ : ℝ}

theorem signal (h : q.home = .inr (z,none)) (x : Draw L.region (L.State B U))
    (R : Finset Site) :
    rimCost (Inner.probe q σ b w R) x = 0 := by
  let V := Inner.probe q σ b w R
  obtain ⟨f,_,hf,he⟩ := V.read.witness (μ := w.posterior V.wall x)
    (ν := w.posterior V.known x)
  have hx (y : Draw L.region (L.State B U)) (hy : V.known.same x y) : f y = f x := by
    symm
    apply hf
    apply Evidence.view_eq.mpr
    refine Evidence.same_join.mpr ⟨hy,?_⟩
    rw [h]
    have hz : Sum.inr z ∈ q.mothers := by
      have hr := q.root
      rw [h] at hr
      exact hr
    exact ⟨fun _ h => (notMem_empty _ h).elim,
      (Sensor.label.mp (q.sees σ b hz hy)).symm⟩
  have hav (D : Evidence (L.State B U)) (hd : V.known.Adds D) :
      (∫ y, f y ∂w.posterior D x) = f x := by
    refine (integral_congr_ae (g := fun _ => f x)
      ((w.stay D x).mono fun y hy => hx y (hd.same hy))).trans ?_
    simp
  exact he.trans (by
    rw [hav V.wall (V.known.left _),hav V.known ⟨Subset.refl _,fun _ _ hu => hu⟩,sub_self])

theorem signal_hit (h : q.home = .inr (z,none)) (hθ : 0 < θ)
    (x : Draw L.region (L.State B U)) :
    (q.probe σ b s w).hit θ x = 0 := by
  apply ite_eq_right
  change ¬ (θ/4 ≤ rimCost (Inner.probe q σ b w q.raw) x)
  rw [q.signal σ b w h]
  exact not_le.mpr (by positivity)

end Spot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
