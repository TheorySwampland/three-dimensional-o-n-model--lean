module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Isolated

/-! Combine the independently chosen radial tests with their exact
speeds. The flux against a separated stress equals the weighted sum
of the individual local charges. -/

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
variable {f : Label S → RealTest}

def combine (ρ : ℝ) (f : Label S → RealTest) : RealTest :=
  ∑ i, speed ρ i • f i

private theorem compact_sum {ι : Type} {u : ι → RealTest}
    (h : ∀ i, HasCompactSupport ⇑(u i)) (s : Finset ι) :
    HasCompactSupport ⇑(∑ i ∈ s, u i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i).add ih

theorem combine_germ (hf : ∀ i, Isolated S ρ t i (f i)) (j : Label S) :
    ∀ᶠ x in 𝓝 (center ρ t j), combine ρ f x = speed ρ j := by
  filter_upwards [eventually_all.mpr fun i => (hf i).germ j] with x hx
  rw [combine,sum_apply,Finset.sum_eq_single j]
  · rw [smul_apply,hx,ite_eq_left rfl,smul_eq_mul,mul_one]
  · intro i _ he
    rw [smul_apply,hx,ite_eq_right he,smul_zero]
  exact fun hn => False.elim (hn (Finset.mem_univ _))

theorem combine_test (hf : ∀ i, Isolated S ρ t i (f i)) : Test S ρ t (combine ρ f) := by
  refine ⟨compact_sum (u := fun i => speed ρ i • f i)
    (fun i => (hf i).compact.smul_left (f := fun _ => speed ρ i)) _,
    fun x hx => ?_,combine_germ hf none,fun x hx => combine_germ hf (some ⟨x,hx⟩)⟩
  filter_upwards [eventually_all.mpr fun i => (hf i).central x hx] with y hy
  simp [combine,sum_apply,smul_apply,hy]

theorem density_combine (h : stress Q) (ρ : ℝ) (f : Label S → RealTest) (x : Point 2) :
    density Q (combine ρ f) x = ∑ i, speed ρ i * density Q (f i) x := by
  simp only [columns h,combine,axis,← Stress.wardPartial_apply,
    map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm ..

theorem flux_combine (hf : ∀ i, Isolated S ρ t i (f i))
    (hq : Conserved Q S ρ t) :
    flux Q (combine ρ f) = ∑ i, speed ρ i * flux Q (f i) := by
  simp only [flux,density_combine hq.tensor]
  rw [integral_finsetSum _ (fun i _ => ((hf i).flat.integrable hq.clear).const_mul _)]
  simp only [integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
