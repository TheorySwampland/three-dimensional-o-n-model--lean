module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Boundary

/-! Two compact clocks with the same germs have exactly the same
physical stress flux. Their difference is supported away from every
singularity, including the full central box. -/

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
variable {g f : RealTest} {x : Point 2} {c : ℝ}

theorem Test.flat (h : Test S ρ t g) : Flat S ρ t g :=
  ⟨h.compact,fun x hx => ⟨_,h.center x hx⟩,⟨_,h.outer⟩,fun x hx => ⟨_,h.stored x hx⟩⟩

theorem outside_difference (hg : ∀ᶠ z in 𝓝 x, g z = c)
    (hf : ∀ᶠ z in 𝓝 x, f z = c) : x ∉ tsupport ⇑(g-f) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [hg,hf] with z hz hz'
  rw [sub_apply,hz,hz',sub_self,Pi.zero_apply]

theorem Test.difference (hg : Test S ρ t g) (hf : Test S ρ t f)
    (hx : x ∈ tsupport ⇑(g-f)) : Free S ρ t x := by
  refine ⟨lt_of_not_ge fun he => outside_difference (hg.center _ he) (hf.center _ he) hx,
    ?_,fun y hy he => ?_⟩
  · rintro rfl
    exact outside_difference hg.outer hf.outer hx
  exact outside_difference (hg.stored y hy) (hf.stored y hy) (he ▸ hx)

def flux (Q : Point 2 → Tensor) (g : RealTest) := ∫ x, density Q g x

theorem Test.compare (hg : Test S ρ t g) (hf : Test S ρ t f)
    (h : Conserved Q S ρ t) : flux Q g = flux Q f := by
  refine sub_eq_zero.mp ?_
  unfold flux
  rw [← integral_sub (hg.flat.integrable h.clear) (hf.flat.integrable h.clear)]
  refine Eq.trans (integral_congr_ae (.of_forall fun z => ?_))
    (h.zero (g := g-f) (hg.compact.sub hf.compact) (fun x hx => hg.difference hf hx))
  dsimp only
  simpa only [neg_one_smul,← sub_eq_add_neg,neg_one_mul] using (density_add Q g f (-1) z).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
