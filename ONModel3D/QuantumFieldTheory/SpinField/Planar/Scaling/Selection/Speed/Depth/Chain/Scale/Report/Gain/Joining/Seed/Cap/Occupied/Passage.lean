module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Projected

/-! The doubled trial has the original disk of convergence. Its
activation weights are joint conditional probabilities, including at
zero parameter and for an empty set of activations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory StatisticalMechanics Critical Filter
open Planar.Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Joining.Experiment.Reading (shrink)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (install Outer margin)
open Meet.Restart (Tight)
open Planar.Recovery.Smooth.Exterior (information)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)

variable {A : Type} [Fintype A] {m n R N r : ℕ} {v : Site} {Δ τ : ℝ}
    {Y : Reader (Word A m)} {μ : FieldLaw 2} {Z : Finset Site}


variable (U : Sensor (Probe → ℝ) (Word A m)) (e : Bool × Site ↪ Site)

variable [MeasurableSpace A] [MeasurableSingletonClass A] (T : Tilt (Word A m))

open Metric

theorem disk {δ H : ℝ} (h : T.Disk δ H) :
    (two U e T μ Δ Z).Disk δ H := by
  refine ⟨h.pos,h.price,h.small,?_,?_⟩
  · intro i a
    change DifferentiableOn ℂ (if i ∈ copyZone e Z then T.u (Function.invFun e i).2 a else 0)
      (ball 0 δ)
    split
    · exact h.smooth _ _
    exact differentiableOn_const _
  intro i a z hz
  change ‖(if i ∈ copyZone e Z then T.u (Function.invFun e i).2 a else 0) z‖ ≤ _
  split
  · exact h.bound _ _ z hz
  rw [Pi.zero_apply,norm_zero]
  exact mul_nonneg h.price (norm_nonneg _)

variable [Nonempty A]

theorem entries_two {s : Finset Site} (hs : s ⊆ copyZone e Z) (q : ↥s → Word A m) :
    Shield.Frontier.Letter.Activation.Record.marginal (two U e T μ Δ Z)
      (entries (two U e T μ Δ Z).base (copyZone e Z)) s q =
      ∫ ω, ∏ i : ↥s,
        (U.read (Reflection.read (if (Function.invFun e i.val).1 then reflectedAt Δ else direct) ω)
          (Function.invFun e i.val).2).mass (q i) ∂μ.toMeasure :=
  partial_atom (T := two U e T μ Δ Z) (B := both U e Δ) (μ := μ) rfl hs q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
