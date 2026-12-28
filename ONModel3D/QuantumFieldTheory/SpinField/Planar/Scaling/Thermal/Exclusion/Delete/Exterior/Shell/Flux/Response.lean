module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Sum

/-! A local infinitesimal charge for each labeled point determines
the entire compact Ward identity. Differentiation uses one finite
coordinate space at the prescribed configuration. -/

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

/-- Vary one label at a time by its own special conformal parameter.
The derivative is read with a radial cutoff in an arbitrarily small
neighborhood of that label. -/
def Response (G : Slots → ℝ → ℝ) (s : Slots) (ρ t : ℝ) (Q : Point 2 → Tensor) : Prop :=
  ∃ F : (Label (Packing.sites s) → ℝ) → ℝ, DifferentiableAt ℝ F 0 ∧
    (G s =ᶠ[𝓝 t] fun u => F ((u-t) • speed ρ)) ∧
    ∀ i : Label (Packing.sites s), ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ ha : 0 < a,
      HasDerivAt (fun b : ℝ => F (b • Pi.single i 1))
        (flux Q (window (center ρ t i) ha)) 0

private theorem line {F : (Label S → ℝ) → ℝ} (hf : DifferentiableAt ℝ F 0)
    (v : Label S → ℝ) (t : ℝ) :
    HasDerivAt (fun u => F ((u-t) • v)) (fderiv ℝ F 0 v) t := by
  have hh : HasFDerivAt F (fderiv ℝ F 0) ((t-t) • v) := by
    rw [sub_self,zero_smul]
    exact hf.hasFDerivAt
  have hd : HasDerivAt (fun u : ℝ => (u-t) • v) v t :=
    ((hasDerivAt_id' t).sub_const t).smul_const v |>.congr_deriv (one_smul ℝ v)
  exact hh.comp_hasDerivAt _ hd

private theorem weighted (D : (Label S → ℝ) →L[ℝ] ℝ) (v : Label S → ℝ) :
    D v = ∑ i, v i * D (Pi.single i 1) := by
  change D v = ∑ i, v i • D (Pi.single i 1)
  simp_rw [← map_smul,← Pi.single_smul,smul_eq_mul,mul_one]
  rw [← map_sum,Finset.univ_sum_single]

theorem Response.law (hr : Response G s ρ t Q) (h : Ready ρ t) (hρ : 120 < ρ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : Inside s) (hq : Conserved Q (Packing.sites s) ρ t) :
    Law G s ρ t Q := by
  obtain ⟨F,hf,he,hg⟩ := hr
  have hc (i : Label (Packing.sites s)) : ∃ g : RealTest,
      Isolated (Packing.sites s) ρ t i g ∧ fderiv ℝ F 0 (Pi.single i 1) = flux Q g := by
    obtain ⟨a,⟨hi,h₁⟩,ha⟩ := (((isolated h hρ ht hs i).and (hg i)).and
      self_mem_nhdsWithin).exists
    refine ⟨_,hi ha,?_⟩
    have h₂ := line hf (Pi.single i 1) 0
    simp only [sub_zero] at h₂
    exact h₂.unique (h₁ ha)
  choose f hi hd using hc
  intro g htest
  refine ((line hf (speed ρ) t).congr_of_eventuallyEq he).congr_deriv ?_
  change _ = flux Q g
  rw [htest.compare (combine_test hi) hq,flux_combine hi hq,weighted]
  exact Finset.sum_congr rfl fun i _ => congrArg (speed ρ i * ·) (hd i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
