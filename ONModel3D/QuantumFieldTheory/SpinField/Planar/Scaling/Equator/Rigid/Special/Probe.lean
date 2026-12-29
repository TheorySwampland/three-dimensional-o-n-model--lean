module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Stream.Experiment

/-! Motion of separated magnetic labels with prescribed, independent
velocities. The center of a magnetic window and its velocity need no
longer coincide. All probes use the same mesh and report scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical NonGaussian Stress.Fixed.Construction
open QFTInfra.Foundation
open Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Ward
open Trace.Source.Local.Report.External (Region)
open Response (mesh)

variable {m : ℕ}

structure Probe (n r M : ℕ) (w u : ℝ) (x : Fin m → Site) (v : Fin m → Point 2)
    (A : Stokes.Potential) : Prop where
  region : Region A (Detector.point (mesh n) ∘ x) v n w (Stream.active M r x)
  bound : ∀ i j k, k ≤ 4 → ∀ p, ‖iteratedFDeriv ℝ k (A i j) p‖ ≤ Stream.cost m * u ^ (-13:ℝ)
  outer : ∀ i j p, (mesh n).val * M ≤ ‖p‖ → A i j p = 0
  marked : ∀ i, ‖Detector.point (mesh n) (x i)‖ ≤ (mesh n).val * M
  speed : ∀ i, ‖v i‖ ≤ (mesh n).val * M
  apart : ∀ i j, i ≠ j → (r:ℝ) ≤ ‖x i-x j‖

def work (ν : Mesh.Grid.Law) (a : Spacing) (l : Fin m → Fin 2)
    (x : Fin m → Site) (v : Fin m → Point 2) :=
  ∑ i, ∑ j, v i j / (2*a.val) * Ward.jump ν l x i j

def average (ν : Mesh.Grid.Law) (l : Fin m → Fin 2) (x : Fin m → Site)
    (v : Fin m → Point 2) (n : ℕ) (h : ℝ) :=
  ∑ y ∈ Stokes.grid m n h, Radial.weights n h y * work ν (mesh n) l (x+y) v

theorem radial {n r M : ℕ} {w u : ℝ} {x : Fin m → Site} {A : Stokes.Potential}
    (e : Stream.Experiment n r M w u x A) :
    Probe n r M w u x (Detector.point (mesh n) ∘ x) A :=
  ⟨e.region,e.bound,e.outer,e.marked,e.marked,e.apart⟩

theorem average_radial (ν : Mesh.Grid.Law) (l : Fin m → Fin 2) (x : Fin m → Site)
    (n : ℕ) (h : ℝ) :
    average ν l x (Detector.point (mesh n) ∘ x) n h = Radial.drift ν l x n h := by
  have he (i j) : Detector.point (mesh n) (x i) j / (2*(mesh n).val) = (x i j:ℝ) / 2 := by
    have hl : 0 < (mesh n).val := (mesh n).property
    rw [Detector.point,mul_comm 2,mul_div_mul_left _ _ hl.ne']
  simp only [average,work,Function.comp_apply,he,Radial.drift]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
end
