module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Insertion

/-! Contract the conserved stress with a single axial special field.
The current is closed on the punctured region outside the central
box. No smoothness is needed on any excluded set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux

open Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable IsCylinderProbe IsScalarProbe Observable
  prediction internalAverage internalAverage_dependsOn dependsOn_box_mono)
open Stress.Fixed.Gap (pairing)
open Stress.Fixed.Gap.Infinity
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Classical Topology ContDiff
open Critical
open Stress (Tensor)
open Stress.Fixed (contraction)
open Stress.Fixed.Gap.Visitor (pulse unitShell compact_unitShell)
open Stress.Fixed.Shell.Visitor (physical physical_local)
open QFTInfra.CFT
open Stress.Fixed.Gap.Visitor (traction)
open Stress.Fixed.Gap.Visitor.Global (window window_one window_zero scaled_compact
  scaled_smooth pulse_trace traction_scale off_shell)
open Shell.Flow (work stress Ready Physical)
open Shell.Flow (coefficient chart total inner_fixed fixed agreement)
open Stress.Fixed.Gap.Visitor (traction_continuous traction_zero rim rim_subset outside_rim)
open Stress.Geometry (radius_smul)
open Stress.WardFlux (jac specialField special_smooth)
open Stress.WardFlux.Single (Killing)
open Stress.Fixed.Construction.Response (transpose_integrable)

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}
variable {ρ t : ℝ} {S : Finset (Point 2)} {G : Slots → ℝ → ℝ} {s : Slots}

def Free (S : Finset (Point 2)) (ρ t : ℝ) (x : Point 2) :=
  41 < ‖x‖ ∧ x ≠ point ρ t ∧ ∀ y ∈ S, x ≠ chart ρ t y

structure Conserved (Q : Point 2 → Tensor) (S : Finset (Point 2)) (ρ t : ℝ) : Prop where
  tensor : stress Q
  smooth : ∀ x, Free S ρ t x → ∀ i j, ContDiffAt ℝ ∞ (fun y => Q y i j) x
  divergence : ∀ x, Free S ρ t x → ∀ i, ∑ j, fderiv ℝ (fun y => Q y i j) x (axis j) = 0

def column (Q : Point 2 → Tensor) (j : Fin 3) (x : Point 2) : ℝ :=
  ∑ i, Q x i j * specialField x 2 i

variable (h : Conserved Q S ρ t)
include h

theorem Conserved.clear : Clear Q S ρ t :=
  fun x hx hy hz => tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (h.smooth x ⟨hx,hy,hz⟩ i j).continuousAt

theorem Conserved.column_smooth {x : Point 2} (hx : Free S ρ t x) (j : Fin 3) :
    ContDiffAt ℝ ∞ (column Q j) x :=
  ContDiffAt.sum fun i _ => (h.smooth _ hx i j).mul
    ((contDiff_apply ℝ _ i).comp (special_smooth 2)).contDiffAt

theorem Conserved.closed {x : Point 2} (hx : Free S ρ t x) :
    ∑ j, fderiv ℝ (column Q j) x (axis j) = 0 := by
  have hq (i j) := (h.smooth x hx i j).differentiableAt (by simp)
  have hv (i : Fin 3) : DifferentiableAt ℝ (fun z => specialField z 2 i) x :=
    ((contDiff_apply ℝ _ i).comp (special_smooth 2)).differentiable (by simp) x
  have he (j : Fin 3) : fderiv ℝ (column Q j) x (axis j) =
      ∑ i, (Q x i j * jac (fun y => specialField y 2) x i j +
        specialField x 2 i * fderiv ℝ (fun y => Q y i j) x (axis j)) := by
    unfold column
    rw [fderiv_fun_sum (A := fun i y => Q y i j * specialField y 2 i)
      (fun i _ => (hq i j).mul (hv i)),sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [fderiv_fun_mul (hq i j) (hv i),add_apply,smul_apply,smul_apply,
      smul_eq_mul,smul_eq_mul]
    rfl
  simp only [he]
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,h.divergence _ hx,mul_zero,add_zero]
  exact Flow.killing_zero (h.tensor x).1 (h.tensor x).2 (Killing.special 2) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
