module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Choice.Diagonal

/-! The chosen diagonal keeps rounded exterior points in the common separated domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction
open Response (mesh mesh_val)
open scoped Topology
open QFTInfra.Foundation
open Stress (position)
open Design (fraction fraction_pos fraction_le fraction_bound)

variable {S : LatticeFamily} {Q : FieldLaw 2} {m : ℕ} {d : Design}
    {η c C r D : ℝ} {l : Fin m → Fin 2} {q : Sequence S Q}

open Selection.Network.Eliminate.Origin.Cap.Traction (Steady Room)
open Selection.Observation.Estimate.Discrete.Common.Stokes (Potential)
open Collision (rounded)

variable (u : Diagonal q d l r D) {f : Fin m → RealTest} {v : Config 2 m} {P : Potential}

def pitch (k : ℕ) := fraction (u.j k)

def spacing (k : ℕ) := mesh (q.n (u.i k))

theorem positive (k : ℕ) : 0 < u.pitch k := fraction_pos _

theorem small : Tendsto u.pitch atTop (𝓝 0) := fraction_bound.tendsto_zero.comp u.level

theorem fine : Vanishing u.spacing := q.real.fine.comp u.lattice

theorem spacing_le : ∀ᶠ k in atTop, (u.spacing k).val ≤ 1 :=
  Tendsto.eventually_le_const zero_lt_one u.fine

theorem close (hr : 0 < r) : ∀ᶠ k in atTop,
    7 * u.pitch k + (u.spacing k).val ≤ 1 ∧ 7 * u.pitch k + (u.spacing k).val ≤ r/4 := by
  have h := (u.small.const_mul 7).add (show Tendsto (fun k => (u.spacing k).val) atTop (𝓝 0)
    from u.fine)
  rw [mul_zero,add_zero] at h
  exact (h.eventually_le_const one_pos).and (h.eventually_le_const (by positivity))

def tests (hf : ∀ i, HasCompactSupport ⇑(f i)) (k : ℕ) (y : Config 2 m) :=
  Integral.tests (u.spacing k) (windows (u.spacing k) (u.pitch k) hf) y

theorem size (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ y, |u.tests hf k y| ≤ C :=
  window_size hf u.fine u.positive u.small

theorem support (hf : ∀ i, HasCompactSupport ⇑(f i)) (hr : Room f v P r D) :
    ∀ᶠ k in atTop, ∀ y, u.tests hf k y ≠ 0 → y ∈ Metric.closedBall 0 (D+2) :=
  window_support hr hf u.fine u.positive u.small

theorem separated (hf : ∀ i, HasCompactSupport ⇑(f i)) (hr : Room f v P r D) :
    ∀ᶠ k in atTop, ∀ y, u.tests hf k y ≠ 0 → ∀ x, Active P x →
      relative (rounded (u.spacing k) ∘ y) x ∈ domain m r D := by
  filter_upwards [u.close hr.radius] with k ⟨hu,hs⟩ y hy x hx
  exact windows_domain hr hf (u.positive k) hu hs hy hx

theorem rounded_limit (y : Config 2 m) :
    Tendsto (fun k => rounded (u.spacing k) ∘ y) atTop (𝓝 y) :=
  tendsto_pi_nhds.mpr fun i =>
    (Collision.tendsto_rounded (y i)).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing u.fine)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Work.Diagonal
end
