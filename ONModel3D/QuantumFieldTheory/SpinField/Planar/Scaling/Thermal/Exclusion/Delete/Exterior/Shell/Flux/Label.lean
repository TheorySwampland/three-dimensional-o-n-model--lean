module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Compare

/-! Index the exterior point and all previously inserted stress
points on the same finite list. Their separate clock speeds are
fixed by their original positions. -/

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

abbrev Label (S : Finset (Point 2)) := Option ↥S

def center (ρ t : ℝ) : Label S → Point 2
  | none => point ρ t
  | some x => chart ρ t x.val

def speed (ρ : ℝ) : Label S → ℝ
  | none => ρ⁻¹
  | some x => ρ⁻¹ * base x.val

theorem center_far (h : Ready ρ t) (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : Inside s) (i : Label (Packing.sites s)) :
    41 < ‖center ρ t i‖ := by
  cases i with
  | none => exact lt_trans (by norm_num : (41:ℝ) < 90) (point_far hρ ht)
  | some y => exact (between h (hs _ y.property)).1

theorem center_injective (h : Ready ρ t) (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : Inside s) : Function.Injective (center (S := Packing.sites s) ρ t) := by
  have hn (x : ↥(Packing.sites s)) : chart ρ t x.val ≠ point ρ t := by
    intro he
    have hlt := (between h (hs _ x.property)).2
    rw [he] at hlt
    exact (point_far hρ ht).not_ge hlt.le
  rintro (_|x) (_|y) he
  · rfl
  · exact False.elim (hn y he.symm)
  · exact False.elim (hn x he)
  exact congrArg some (Subtype.ext (h.injective (hs _ x.property) (hs _ y.property) he))

structure Isolated (S : Finset (Point 2)) (ρ t : ℝ) (i : Label S) (g : RealTest) : Prop where
  compact : HasCompactSupport ⇑g
  central : ∀ x : Point 2, ‖x‖ ≤ 41 → ∀ᶠ y in 𝓝 x, g y = 0
  germ : ∀ j : Label S, ∀ᶠ y in 𝓝 (center ρ t j), g y = if i = j then 1 else 0

theorem Isolated.flat {i : Label S} {g : RealTest} (h : Isolated S ρ t i g) :
    Flat S ρ t g :=
  ⟨h.compact,fun x hx => ⟨_,h.central x hx⟩,⟨_,h.germ none⟩,
    fun x hx => ⟨_,h.germ (some ⟨x,hx⟩)⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
