module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Measurement

/-! Use only the fixed three-dimensional shell, its explicit kernel
and observations of finite energy labels. The first separation works
for all physical radii, labels and lattice probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell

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

def Tests (C : Frame P l) (S : Motion P) (N : ι → ℕ) (M : ℝ) (J : ℕ) : Prop :=
  ∀ b > (0:ℝ), ∀ r : ι → ℕ, Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b) →
  ∀ X : ι → Observable, ∀ U > (0:ℝ), Priced l r X U →
    ∀ L : ℝ, ∀ x ∈ band P.heat L, ∃ G : Slots → ℝ → ℝ,
      Measurements l X r (factor J) M ‖S.initial x‖ G ∧
      Endpoint C (fun i => distance (r i) J) X (S.terminal (2*(factor J*b)) x) (G [] 1)

theorem system (ht : Current.BoundedTwist) (hn : Tendsto N l atTop) (hh : RegularHeat P)
    (hp : PositivePlane C) (hu : S.UnitStep) (ha : Plates C S N)
    (hm : 0 ≤ M) (hs : ∀ᶠ J in atTop, Tests C S N M J)
    (hl : ∀ᶠ J in atTop, ∀ b > (0:ℝ), ∀ r : ι → ℕ,
      Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b) → Local C r (fun i => distance (r i) J)) :
    ∃ A > (0:ℝ), ∀ᶠ J in atTop, System C S N J A := by
  obtain ⟨L,hL,hk⟩ := active
  let := area_finite
  refine Motion.construct (η := Entry) ht hn hh hp hu ha ?_ area_le fraction_pos
    fraction_le hm hL.le ?_ hl
  · simp [QFTInfra.Foundation.Point]
  filter_upwards [hs] with J hj
  have h₁ : 1 ≤ factor J := by
    have := Detection.Mixing.factor_mono (Nat.zero_le J)
    exact (show 1 ≤ factor 0 by norm_num [factor]).trans this
  intro b hb r hr X U hU hx d x hd
  obtain ⟨G,hG,he⟩ := hj b hb r hr X U hU hx d x hd
  refine ⟨extend G,hG.variation (fun t ht s => hk _ h₁ t ht s area),?_⟩
  rwa [extend_eq empty_inside]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell
