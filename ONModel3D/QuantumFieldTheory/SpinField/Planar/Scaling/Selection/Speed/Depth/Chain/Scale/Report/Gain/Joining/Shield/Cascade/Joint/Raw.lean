module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Integral
import Mathlib.Tactic.Ring

/-! The same field sample realizes every translated observation and every reflected copy. Both identities come from reindexing the vector Riemann sum. -/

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

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}

open scoped InnerProductSpace

theorem reindex (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (σ : Ω) (e : Equiv.Perm Site) (f g : SpinTest 2)
    (he : ∀ x, g (location b (e x)) = f (location b x)) :
    sample S z b (σ ∘ e) f = sample S z b σ g := by
  refine Eq.symm ((e.hasSum_iff.mpr ((lattice_scaled hS z b).2 σ g)).unique ?_)
  apply ((lattice_scaled hS z b).2 (σ ∘ e) f).congr_fun
  intro x
  exact congrArg (fun v => b.val^3 * (z b).val * ⟪v,(σ (e x)).val⟫_ℝ) (he x)

theorem sample_move (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (x : Site) (σ : Ω) :
    sample S z b (QFTInfra.Lattice.MaximalCorrelation.translate x σ) = Annulus.move (location b x) (sample S z b σ) := by
  apply ContinuousLinearMap.ext
  intro f
  refine reindex hS z b σ (Equiv.addLeft x) f
    (SchwartzMap.compSubConstCLM ℝ (location b x) f) fun y => ?_
  change f (location b (x+y) - location b x) = _
  apply congrArg f
  funext i
  simp [location,mul_add]

theorem reflected_site (h : ℤ) : Function.Involutive (axisReflection 2 h) := by
  intro x
  simp only [axisReflection, Function.update_idem, Function.update_self, sub_sub_cancel,
    Function.update_eq_self]

theorem sample_reflect (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (n : ℕ) (σ : Ω) :
    sample S z b (σ ∘ axisReflection 2 (2 * (2 * n : ℕ))) =
      reflect (b.val * n) (sample S z b σ) := by
  apply ContinuousLinearMap.ext
  intro f
  let h : ℤ := 2 * (2 * n : ℕ)
  let e : Equiv.Perm Site := ⟨axisReflection 2 h,axisReflection 2 h,
    reflected_site h,reflected_site h⟩
  refine reindex hS z b σ e f (reverseTest (b.val * n) f) fun y => ?_
  rw [reflected_apply]
  apply congrArg f
  funext i
  rw [plane_apply]
  by_cases hi : i = 2
  · simp [e,location,h,hi,axisReflection]
    ring
  change (if i = 2 then _ else location b (axisReflection 2 h y) i) = _
  simp [location,hi,axisReflection]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
