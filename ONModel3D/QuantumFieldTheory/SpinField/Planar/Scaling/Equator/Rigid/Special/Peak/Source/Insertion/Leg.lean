module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Charge
import Mathlib.Tactic.Ring

/-! Each differentiated insertion has a volume term with the
local field removed and an endpoint term carrying the contact
coefficient. These terms are in the same absolute magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open scoped Topology

open Critical NonGaussian Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift)

def bulk (F : Frame) (u : ℝ) (z : Site) (f : Point 2 → ℝ) : Observable :=
  shift z F.A * fun σ => exp (-F.field (F.removed u z f) σ)

def leg (F : Frame) (u : ℝ) (z : Site) (f ω b : Point 2 → ℝ) : Observable :=
  -(bulk F u z f * F.field (F.removed u z (driveTest F f ω b))) -
    (charge F u z f ω * b (F.position z)) • F.point (F.position z)

theorem insert_eq (F : Frame) (u : ℝ) (z : Site) (f ω : Point 2 → ℝ) :
    F.insert u z f ω = bulk F u z f -
      (F.correction u z ω * f (F.position z)) • F.point (F.position z) := rfl

variable {F : Frame} {W ω b : Point 2 → ℝ}

theorem bulk_tangent (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    {f g : ℝ → Point 2 → ℝ} (h : Curve f g) (u : ℝ) (z : Site) :
    Tangent (fun r => bulk F u z (f r))
      (fun r => -(bulk F u z (f r) * F.field (F.removed u z (g r)))) := by
  have hx := ((removed_curve F h u z).field hρ).neg.exponential
  have hs : IsBoundedObservable (shift z F.A) := hA.translate z
  have ht := (Tangent.constant hs).mul hx
  convert ht using 1
  · rfl
  · funext r σ
    simp only [bulk, Pi.mul_apply, Pi.neg_apply, Pi.zero_apply, Pi.add_apply]
    ring

theorem insert_tangent
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u : ℝ) (z : Site) :
    Tangent (fun r : ℝ => F.insert u z (F.source W (ω + r • b)) (ω + r • b))
      (fun r => leg F u z (F.source W (ω + r • b)) (ω + r • b) b) :=
  (bulk_tangent hρ hA (source_curve hν hW hK ho hb) u z).sub (charge_tangent hν hρ u z W ω b)

theorem weight_tangent (hρ : 0 < F.ρ)
    {f g : ℝ → Point 2 → ℝ} (h : Curve f g) :
    Tangent (fun t => F.weight (f t)) (fun t => F.weight (f t) * F.field (g t)) :=
  (h.field hρ).exponential

theorem source_bounds
    (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hW : Continuous W) (hK : HasCompactSupport W) (ho : Continuous ω) (hb : Continuous b)
    (u : ℝ) (z : Site) :
    IsBoundedObservable (F.weight (F.source W ω)) ∧
    IsBoundedObservable (F.insert u z (F.source W ω) ω) ∧
    IsBoundedObservable (leg F u z (F.source W ω) ω b) := by
  have hc := source_curve hν hW hK ho hb
  simpa only [zero_smul, add_zero] using And.intro
    (weight_tangent hρ hc).bounded.1 (insert_tangent hν hρ hA hW hK ho hb u z).bounded

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Insertion
end
