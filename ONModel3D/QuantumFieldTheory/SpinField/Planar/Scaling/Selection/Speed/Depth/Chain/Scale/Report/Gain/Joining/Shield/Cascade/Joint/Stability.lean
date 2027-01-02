module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Approximation
import Mathlib.Tactic.Ring

/-! Mean convergence of unit tests survives all finite products and every measure-preserving change of view. This covers all prefixes on the original field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Division (UnitTest integral_distance first_le clip_distance pull)
open Recovery.Relay.Label (clip clip_nonneg clip_le_one)
open Finset
variable {F G : ℕ → Field 2 → ℝ}

namespace Approx

theorem mean (h : Approx μ X F) :
    Tendsto (fun n => ∫ ω, F n ω ∂μ.toMeasure) atTop (𝓝 (∫ ω, X ω ∂μ.toMeasure)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h.close
  rw [dist_comm,Real.dist_eq]
  exact integral_distance (h.original.integrable _) ((h.bounded n).integrable _)

theorem comp (h : Approx μ X F) {T : Φ → Φ}
    (ht : MeasurePreserving T μ.toMeasure μ.toMeasure) :
    Approx μ (X ∘ T) (fun n => F n ∘ T) := by
  refine ⟨h.original.comp ht.measurable,fun n => (h.bounded n).comp ht.measurable,
    h.close.congr fun n => ?_⟩
  exact (pull ht ((h.original.1.sub (h.bounded n).1).abs.aestronglyMeasurable)).symm

theorem mul (h : Approx μ X F) (g : Approx μ Y G) :
    Approx μ (X*Y) (fun n => F n * G n) := by
  have ht := h.close.add g.close
  rw [zero_add] at ht
  refine ⟨h.original.mul g.original,fun n => (h.bounded n).mul (g.bounded n),
    squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) ht⟩
  have ha := ((h.original.integrable μ.toMeasure).sub ((h.bounded n).integrable _)).abs
  have hb := ((g.original.integrable μ.toMeasure).sub ((g.bounded n).integrable _)).abs
  have hc := (((h.original.mul g.original).integrable μ.toMeasure).sub
    (((h.bounded n).mul (g.bounded n)).integrable _)).abs
  refine le_trans ?_ (integral_add ha hb).le
  refine integral_mono hc (ha.add hb) fun ω => ?_
  change |X ω * Y ω - F n ω * G n ω| ≤ |X ω - F n ω| + |Y ω - G n ω|
  rw [show X ω * Y ω - F n ω * G n ω =
    (X ω-F n ω)*Y ω + F n ω*(Y ω-G n ω) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (g.original.bound _))
    (mul_le_of_le_one_left (abs_nonneg _) ((h.bounded n).bound _))

theorem product {I : Type} {f : I → Φ → ℝ} {g : ℕ → I → Φ → ℝ} {D : Finset I}
    (h : ∀ i ∈ D, Approx μ (f i) (fun n => g n i)) :
    Approx μ (fun ω => ∏ i ∈ D, f i ω) (fun n ω => ∏ i ∈ D, g n i ω) := by
  induction D using Finset.induction_on with
  | empty =>
    have hu : UnitTest (fun _ : Φ => (1:ℝ)) :=
      ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
    simp only [prod_empty]
    exact ⟨hu,fun _ => hu,by
      simp only [sub_self,abs_zero,integral_zero]
      exact tendsto_const_nhds⟩
  | @insert i D hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Approx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
