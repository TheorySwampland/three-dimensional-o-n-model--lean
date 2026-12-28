module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Eval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Allow.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Trial.Active

/-! A uniformly moving atom joins the distant packet at the stage
of its other labels. The choice of atom can vary with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter
open FirstZero.Return (Tail)
open FirstZero.Orbit (stage eventual_uniform)
open Cloud (Stage atom points)
open Pole (tip remote far_admits)
open NonGaussian.Harmonic.Spatial (point)
open List (replicate)
open scoped Topology

export FirstZero.Orbit.Leg (Moving exterior)

def joinedAt (U : Tail) (ν : Path) (z : UnitFn) (Γ : Ring.Gauge) (j : ℕ) (R : ℝ)
    (p : Stage → Site) :=
  coeff U ν z (fun a => atom (p a) :: points (replicate j tip) a)
    (points (replicate (j+1) (remote R))) / Γ.radial R ^ (j+1)

variable {ν : Path} {z : UnitFn}

theorem source_of_trial_at {Γ : Ring.Gauge} (U : Tail) {r R ε c : ℝ} {k : ℕ} {F : (Stage → Site) → ℝ}
    (hr : 2 ≤ r) (hR : |c| ≤ R) (hε : 0 < ε)
    (hl : ∀ {p}, Moving U p → Tendsto (fun a : Stage => Pole.trialAt (ν a.2) z Γ k r p a) (stage U : Filter Stage) (𝓝 (F p)))
    (hf : ∀ {p}, Moving U p → |F p - c| ≤ ε/2) :
    SourceAt U ν z Γ (1/4) R 1 ε (r/2) (k+4) (replicate k tip) (replicate (k+1) (remote r)) c := by
  have hu : ∀ᶠ a in (stage U : Filter Stage), ∀ i : Site, ‖point a.2 i‖ ≤ 1 →
      |Pole.trialAt (ν a.2) z Γ k r (fun _ => i) a - c| ≤ ε := by
    refine eventual_uniform U (S := fun a => {i : Site | ‖point a.2 i‖ ≤ 1})
      (H := fun a i => |Pole.trialAt (ν a.2) z Γ k r (fun _ => i) a - c| ≤ ε) ?_
    intro p hp
    filter_upwards [Metric.tendsto_nhds.mp (hl hp) _ (half_pos hε)] with a ha
    rw [Real.dist_eq] at ha
    exact (abs_sub_le _ (F p) _).trans ((add_le_add ha.le (hf hp)).trans_eq (add_halves _))
  exact ((exterior U (far_admits k le_rfl hr)).and hu).mono fun _ ha => ⟨ha.1,hR,ha.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
end
