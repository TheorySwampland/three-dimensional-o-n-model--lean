module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Clear

/-! The compact part of the transported field has exactly the
physical work as its flux density. We can add a large window using
linearity without a new tensor estimate. -/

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

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}
variable {ρ t : ℝ} {S : Finset (Point 2)} {G : Slots → ℝ → ℝ} {s : Slots}

theorem core_density (h : Ready ρ t) (hq : stress Q)
    (S : Finset (Point 2)) (x : Point 2) :
    density Q (core h S) x = work Q (Flow.field S ρ t) x := by
  have he (i j : Fin 3) : traction (core h S) 2 x i j =
      (velocity ρ x j * Flow.direction S ρ t x i +
        velocity ρ x i * Flow.direction S ρ t x j) / 2 := by
    rw [traction,Matrix.of_apply,core_derivative,core_derivative]
    simp only [velocity,Pi.smul_apply,smul_eq_mul]
    ring
  rw [density,work,h.strain_pair (hq x).1 (hq x).2]
  simp only [contraction,he,← mul_div_assoc,mul_add,← Finset.sum_div,
    Finset.sum_add_distrib,Matrix.vecMulVec_apply]
  rw [Flow.symmetric_sum (hq x).1 (fun i j => velocity ρ x i * Flow.direction S ρ t x j)]
  ring

theorem density_add (Q : Point 2 → Tensor) (g k : RealTest) (c : ℝ) (x : Point 2) :
    density Q (g+c • k) x = density Q g x + c * density Q k x := by
  simp only [density,contraction,traction,Matrix.of_apply,map_add,map_smul,
    add_apply,smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem compact_flat (h : Ready ρ t) (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : Inside s) : Flat (Packing.sites s) ρ t (core h (Packing.sites s)) := by
  refine ⟨core_compact h _,fun x hx => ⟨ρ⁻¹*(0-1),?_⟩,⟨0,?_⟩,fun x hx =>
    ⟨ρ⁻¹*(base x-1),?_⟩⟩
  · filter_upwards [(continuous_norm.tendsto x).eventually_lt_const (by linarith : ‖x‖ < 59)]
      with y hy
    rw [core_apply,coeff_inside h hy.le]
  · filter_upwards [(continuous_norm.tendsto _).eventually_const_lt (point_far hρ ht)] with y hy
    rw [core_apply,coeff_outside h hy.le,sub_self,mul_zero]
  filter_upwards [coeff_near h hx (hs x hx)] with y hy
  rw [core_apply,hy]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
