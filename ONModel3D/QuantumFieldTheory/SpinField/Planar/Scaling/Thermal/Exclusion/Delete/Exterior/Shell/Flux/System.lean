module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.System

/-! For the physical system use only local charges in isolated
balls, conservation off the marked points and actual lattice samples.
The large cutoff, spatial changes of variables and ordered estimates
are supplied by the preceding arguments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux

open Packing (radius radius_le radius_pos Admits gap_le_one)
open Filter
open scoped Classical Topology ContDiff
open QFTInfra.Foundation QFTInfra.CFT
open Stress.WardFlux (specialField special_smooth)
open MeasureTheory
open Motion (Start Sample Variation Endpoint Plates UnitStep)
open Selection.Threshold (Fiber band)
open Detection.Mixing (distance factor factor_pos Priced Local PositivePlane RegularHeat)
open Detection.Positive.Cross (Frame)
open Stress.Fixed (Observable)

variable {ι : Type*} {l : Filter ι} {X : ι → Observable} {r p N : ι → ℕ}
    {P : Fiber} [CompleteSpace P.E] {C : Frame P l} {S : Motion P} {M L ρ t : ℝ}
    {G : Slots → ℝ → ℝ}

structure Probes (l : Filter ι) (X : ι → Observable) (r : ι → ℕ)
    (M L : ℝ) (G : Slots → ℝ → ℝ) : Prop where
  start : ∀ s, Valid s → Start l X r (Packing.sites s) M L (G s 0)
  sample : ∃ R ≥ (0:ℝ), ∀ s, Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1,
    Sample l X r (Packing.sites s) M R (G s t)

def Measured (C : Frame P l) (S : Motion P) (N : ι → ℕ) (M : ℝ) (J : ℕ) : Prop :=
  ∀ b > (0:ℝ), ∀ r : ι → ℕ, Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b) →
  ∀ X : ι → Observable, ∀ U > (0:ℝ), Priced l r X U →
    ∀ L : ℝ, ∀ x ∈ band P.heat L, ∃ G : Slots → ℝ → ℝ,
      Probes l X r M ‖S.initial x‖ G ∧ Charges (factor J) G ∧
      Endpoint C (fun i => distance (r i) J) X (S.terminal (2*(factor J*b)) x) (G [] 1)

theorem factor_top : Tendsto factor atTop atTop := by
  have h : Tendsto (fun J : ℕ => (2:ℝ)^J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  exact h.atTop_mul_const (by norm_num : (0:ℝ)<2)

theorem system (ht : Current.BoundedTwist) (hn : Tendsto N l atTop) (hh : RegularHeat P)
    (hp : PositivePlane C) (hu : S.UnitStep) (ha : Plates C S N)
    (hm : 0 ≤ M) (hs : ∀ᶠ J in atTop, Measured C S N M J)
    (hl : ∀ᶠ J in atTop, ∀ b > (0:ℝ), ∀ r : ι → ℕ,
      Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b) → Local C r (fun i => distance (r i) J)) :
    ∃ A > (0:ℝ), ∀ᶠ J in atTop, System C S N J A := by
  refine Shell.system ht hn hh hp hu ha hm ?_ hl
  filter_upwards [hs,factor_top.eventually_gt_atTop 120,factor_top.eventually Flow.ready]
    with J hj hρ hready
  intro b hb r hr X U hU hx d x hd
  obtain ⟨G,hg,hq,he⟩ := hj b hb r hr X U hU hx d x hd
  exact ⟨G,⟨hg.start,hg.sample,hq.ward ht hρ hready⟩,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
