module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Conserved

/-! Integrate the compact test by parts against the closed current.
The support assumption keeps every derivative in the separated region. -/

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
variable {g k' : RealTest}

theorem columns (h : stress Q) (g : RealTest) (x : Point 2) :
    density Q g x = ∑ j, column Q j x * fderiv ℝ g x (axis j) := by
  have he (a b : Fin 3) : traction g 2 x a b =
      (specialField x 2 b * fderiv ℝ g x (axis a) +
        specialField x 2 a * fderiv ℝ g x (axis b)) / 2 := by
    rw [traction,Matrix.of_apply,Stress.wardPartial_apply,Stress.wardPartial_apply]
    unfold axis
    ring
  simp only [density,contraction,he,← mul_div_assoc,mul_add,← Finset.sum_div,
    Finset.sum_add_distrib]
  rw [Flow.symmetric_sum (h x).1 (fun a b => specialField x 2 a * fderiv ℝ g x (axis b))]
  rw [add_self_div_two]
  simp only [column,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

theorem Conserved.zero (h : Conserved Q S ρ t) (hg : HasCompactSupport ⇑g)
    (hs : ∀ x ∈ tsupport ⇑g, Free S ρ t x) : (∫ x, density Q g x) = 0 := by
  have hh (a : Fin 3) := transpose_integrable (F := column Q a)
    (axis a) (g.smooth _) hg (fun x hx => h.column_smooth (hs _ hx) a)
  simp only [columns h.tensor]
  rw [integral_finsetSum _ (fun a _ => (hh a).1)]
  simp only [(hh _).2.2,Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun a _ => (hh a).2.1),neg_eq_zero]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  dsimp only [Pi.zero_apply]
  rw [← Finset.sum_mul]
  by_cases hx : x ∈ tsupport ⇑g
  · rw [h.closed (hs x hx),zero_mul]
  rw [image_eq_zero_of_notMem_tsupport hx,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
