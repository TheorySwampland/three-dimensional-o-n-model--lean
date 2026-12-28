module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Point

/-! A separated tensor need only be continuous outside the central
box and away from the active points. A compact test constant near
each of those regions therefore has an integrable flux. -/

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

def Clear (Q : Point 2 → Tensor) (S : Finset (Point 2)) (ρ t : ℝ) : Prop :=
  ∀ x : Point 2, 41 < ‖x‖ → x ≠ point ρ t →
    (∀ y ∈ S, x ≠ chart ρ t y) → ContinuousAt Q x

theorem between (h : Ready ρ t) (hu : u ∈ region (Point 2)) :
    41 < ‖chart ρ t u‖ ∧ ‖chart ρ t u‖ < 90 := by
  have he := h.close.distortion u 0
  rw [inner_fixed (by norm_num : ‖(0:Point 2)‖ ≤ 60),
    (agreement hu ρ t).self_of_nhds,dist_zero_right,dist_zero_right] at he
  constructor <;> linarith only [hu.1,hu.2,he.1,he.2]

theorem Clear.continuous (hc : Clear Q (Packing.sites s) ρ t)
    (h : Ready ρ t) (hρ : 120 < ρ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hs : Inside s)
    (hu : u ∈ region (Point 2)) (hn : u ∉ Packing.sites s) :
    ContinuousAt Q (chart ρ t u) := by
  have hh := between h hu
  refine hc _ hh.1 (fun he => ?_) fun y hy he => hn (h.injective hu (hs _ hy) he ▸ hy)
  exact hh.2.not_ge ((point_far hρ ht).le.trans_eq (congrArg norm he.symm))

structure Flat (S : Finset (Point 2)) (ρ t : ℝ) (g : RealTest) : Prop where
  compact : HasCompactSupport ⇑g
  center : ∀ x : Point 2, ‖x‖ ≤ 41 → ∃ c : ℝ, ∀ᶠ y in 𝓝 x, g y = c
  outer : ∃ c : ℝ, ∀ᶠ y in 𝓝 (point ρ t), g y = c
  stored : ∀ x ∈ S, ∃ c : ℝ, ∀ᶠ y in 𝓝 (chart ρ t x), g y = c

theorem Flat.integrable {g : RealTest} (hg : Flat S ρ t g) (hc : Clear Q S ρ t) :
    Integrable (density Q g) := by
  have hp : IsCompact (rim g) :=
    hg.compact.isCompact.of_isClosed_subset (isClosed_tsupport _) (rim_subset g)
  have hh : ContinuousOn (density Q g) (rim g) := by
    intro x hx
    have ht : Continuous (fun z : Tensor × Tensor => contraction z.1 z.2) := by
      unfold contraction
      fun_prop
    have hi : ContinuousAt Q x := by
      refine hc x (lt_of_not_ge fun he => ?_) ?_ ?_
      · obtain ⟨c,hc'⟩ := hg.center _ he
        exact outside_rim hc' hx
      · rintro rfl
        obtain ⟨_,he⟩ := hg.outer
        exact outside_rim he hx
      intro y hy he
      obtain ⟨_,hh⟩ := hg.stored _ hy
      exact outside_rim hh (he ▸ hx)
    exact (ht.continuousAt.comp (hi.prodMk (traction_continuous g 2).continuousAt)).continuousWithinAt
  refine (hh.integrableOn_compact hp).integrable_of_forall_notMem_eq_zero ?_
  intro x hx
  simp [density,traction_zero 2 hx,contraction]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
