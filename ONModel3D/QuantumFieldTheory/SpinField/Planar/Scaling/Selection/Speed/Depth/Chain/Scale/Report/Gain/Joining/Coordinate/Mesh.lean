module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Continuation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Weak
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed combination of smooth interior windows approximates
the same point labels on each nearby space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection

open Filter Finset MeasureTheory Critical Stress QFTInfra.Foundation
open Critical.Interaction (Kernel)
open Stress.Geometry
open Stress.Multiple.Expansion.Window (Block Word Valid kelvin kelvin_acts)
open Stress.Shear.Net.Window (mass Atom)
open Stress.Insertion.Radial (state)
open Spherical (Data Hall CompactBound)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ d C ε : ℝ}
    {I : Type*} {l : Filter I} {k : I → Kernel 2} {δ : I → ℝ}

open Spherical (labels smooth point Weak smooth_dense smooth_pair_limit weak_labels)
open Network.Flow.Cut (Combination evaluate_single norm_of_pair)

variable [l.IsCountablyGenerated]
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hi : ∀ᶠ i in l, (magneticExtension (k i)).IsConformal (fun _ => δ i))
    (hb : CompactBound l k δ)
    (hp : ∀ x y : Combination, Tendsto
      (fun i => ⟪labels (k i) (δ i) x,labels (k i) (δ i) y⟫) l
        (𝓝 ⟪labels K Δ x,labels K Δ y⟫))

include hc hi hb hp

theorem label_distance (x : Combination) (p : Spherical.Polynomial) :
    Tendsto (fun i => ‖labels (k i) (δ i) x - smooth (k i) (δ i) p‖) l
      (𝓝 ‖labels K Δ x - smooth K Δ p‖) := by
  have ht := (weak_labels hp x).smooth_pair hc hi hb p
  have hu : Tendsto (fun i => ⟪smooth (k i) (δ i) p,labels (k i) (δ i) x⟫) l
      (𝓝 ⟪smooth K Δ p,labels K Δ x⟫) := by
    rw [real_inner_comm]
    exact ht.congr fun _ => real_inner_comm ..
  apply norm_of_pair
  simp only [inner_sub_left,inner_sub_right]
  exact ((hp x x).sub hu).sub (ht.sub (smooth_pair_limit hc hi hb hp p p))

theorem approximate (x : Combination) (he : 0 < ε) :
    ∃ p : Spherical.Polynomial,
      ‖labels K Δ x - smooth K Δ p‖ < ε ∧
        ∀ᶠ i in l, ‖labels (k i) (δ i) x - smooth (k i) (δ i) p‖ ≤ ε := by
  obtain ⟨p,hp'⟩ := Metric.denseRange_iff.mp (smooth_dense hc) (labels K Δ x) ε he
  rw [dist_eq_norm] at hp'
  exact ⟨p,hp',(label_distance hc hi hb hp x p).eventually_le_const hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Reflection
end
