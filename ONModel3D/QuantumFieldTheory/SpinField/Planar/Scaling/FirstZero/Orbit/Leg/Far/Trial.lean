module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Far.Eval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Trial.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Far.Source.Sum
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg.Allow.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Select

/-! At a fixed remote radius, the lattice trial converges for every
moving choice of the remaining leg. Uniformity on the whole unit ball
follows by making a single choice at each stage. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg

open Collision Filter
open Return (Tail)
open Cloud (Stage points value)
open Collision.Ring (factor)
open Pole (sum tip remote trial trial_eq tendsto_sum disjoint_remote tip_bound far_admits)
open NonGaussian.Harmonic.Spatial (point)
open List (replicate)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem tendsto_trial_at (U : Tail) (h : SeparatedBound ν z) (Γ : Ring.Gauge)
    (k : ℕ) {R : ℝ} (hR : 2 ≤ R) {p : Stage → Site} (hp : Moving U p) :
    Tendsto (Pole.trialAt ν z Γ k R p) (stage U : Filter Stage)
      (𝓝 (Pole.normalRatio Γ R k * sum 0 (fun j => joinedAt U ν z Γ j R p) (fun j => pureAt U ν z Γ j R) k)) := by
  have hb (j : ℕ) : Tendsto (fun a =>
      value ν z (points (replicate j tip)) (points (replicate j (remote R))) a / Γ.radial R ^ j)
      (stage U : Filter Stage) (𝓝 (pureAt U ν z Γ j R)) :=
    (tendsto_joint_on U h (disjoint_remote (tip_bound j) j hR)).div_const _
  exact ((tendsto_sum 0 k (fun j => hp.tendsto_joined_at h Γ j hR) hb).const_mul
    (Pole.normalRatio Γ R k)).congr fun a =>
    (Pole.trial_eq_at h.free z Γ k (by linarith only [hR]) p a).symm

theorem source_of_trial_at {Γ : Ring.Gauge} (U : Tail) {r R ε c : ℝ} {k : ℕ} {F : (Stage → Site) → ℝ}
    (hr : 2 ≤ r) (hR : |c| ≤ R) (hε : 0 < ε)
    (hl : ∀ {p}, Moving U p → Tendsto (Pole.trialAt ν z Γ k r p) (stage U : Filter Stage) (𝓝 (F p)))
    (hf : ∀ {p}, Moving U p → |F p - c| ≤ ε/2) :
    SourceAt U ν z Γ (1/4) R 1 ε (r/2) (k+4) (replicate k tip) (replicate (k+1) (remote r)) c := by
  have hu : ∀ᶠ a in (stage U : Filter Stage), ∀ i : Site, ‖point a.2 i‖ ≤ 1 →
      |Pole.trialAt ν z Γ k r (fun _ => i) a - c| ≤ ε := by
    refine eventual_uniform U (S := fun a => {i : Site | ‖point a.2 i‖ ≤ 1})
      (H := fun a i => |Pole.trialAt ν z Γ k r (fun _ => i) a - c| ≤ ε) ?_
    intro p hp
    filter_upwards [Metric.tendsto_nhds.mp (hl hp) _ (half_pos hε)] with a ha
    rw [Real.dist_eq] at ha
    exact (abs_sub_le _ (F p) _).trans ((add_le_add ha.le (hf hp)).trans_eq (add_halves _))
  exact ((exterior U (far_admits k le_rfl hr)).and hu).mono fun _ ha => ⟨ha.1,hR,ha.2⟩

theorem tendsto_trial (U : Tail) (h : Regular ν z Δ) (_hg : GridLimit ν z (powerKernel Δ))
    (k : ℕ) {R : ℝ} (hR : 2 ≤ R) {p : Stage → Site} (hp : Moving U p) :
    Tendsto (trial ν z Δ k R p) (stage U : Filter Stage)
      (𝓝 (sum Δ (fun j => joined U ν z Δ j R p) (fun j => Leg.pure U ν z Δ j R) k)) := by
  have ht := tendsto_trial_at U h.separated (Ring.homogeneous Δ) k hR hp
  rw [Pole.normalRatio_sum Δ (by linarith only [hR] : 0 < R)] at ht
  exact ht

theorem source_of_trial (U : Tail) {r R ε c : ℝ} {k : ℕ} {F : (Stage → Site) → ℝ}
    (hr : 2 ≤ r) (hR : |c| ≤ R) (hε : 0 < ε)
    (hl : ∀ {p}, Moving U p → Tendsto (trial ν z Δ k r p) (stage U : Filter Stage) (𝓝 (F p)))
    (hf : ∀ {p}, Moving U p → |F p - c| ≤ ε/2) :
    Source U ν z Δ (1/4) R 1 ε (r/2) (k+4) (replicate k tip) (replicate (k+1) (remote r)) c :=
  source_of_trial_at (Γ := Ring.homogeneous Δ) U hr hR hε hl hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Leg
