module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Clip.Reassemble

/-! The hard-hole discrepancy vanishes on all measurable subsets. This stronger property permits cutting a marked forest according to its actual side at the insertion point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
local notation "ρ" => QFTInfra.Foundation.radius
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {x y : Vector} {t : ℝ}

open Selection.Letter.Period.Magnetic.Insertion
open Selection.Letter.Period.Magnetic.Insertion.Weak (Approach)
open Finset

variable {J : Type} [CommRing J] [Algebra ℝ J]
    {f g : ℕ → Vector → J} {Ω : Set Vector}

def VanishesOn (f : ℕ → Vector → J) : Prop :=
  ∀ Ω, MeasurableSet Ω → Approach Ω f 0

namespace VanishesOn

theorem add (hf : VanishesOn f) (hg : VanishesOn g) :
    VanishesOn (fun j y => f j y + g j y) := by
  intro Ω hΩ
  simpa only [add_zero] using (hf Ω hΩ).add (hg Ω hΩ)

theorem sub (hf : VanishesOn f) (hg : VanishesOn g) :
    VanishesOn (fun j y => f j y - g j y) := by
  intro Ω hΩ
  simpa only [sub_zero] using (hf Ω hΩ).sub (hg Ω hΩ)

theorem left (hf : VanishesOn f) (a : J) : VanishesOn (fun j y => a * f j y) := by
  intro Ω hΩ
  simpa only [mul_zero] using (hf Ω hΩ).left a

theorem right (hf : VanishesOn f) (a : J) : VanishesOn (fun j y => f j y * a) := by
  intro Ω hΩ
  simpa only [zero_mul] using (hf Ω hΩ).right a

theorem sum {ι : Type} (s : Finset ι) {F : ι → ℕ → Vector → J}
    (h : ∀ i ∈ s, VanishesOn (F i)) : VanishesOn (fun j y => ∑ i ∈ s, F i j y) := by
  intro Ω hΩ
  simpa only [sum_const_zero] using Approach.sum s (fun i hi => h i hi Ω hΩ)

theorem congr (hf : VanishesOn f) (he : ∀ᶠ j in atTop, ∀ y, f j y = g j y) :
    VanishesOn g :=
  fun Ω hΩ => (hf Ω hΩ).congr (he.mono fun _ h => .of_forall h)

theorem indicator (hf : VanishesOn f) (hΩ : MeasurableSet Ω) :
    VanishesOn (fun j => Ω.indicator (f j)) := by
  intro E hE
  apply Clip.of_indicator hE
  have he := (hf (E ∩ Ω) (hE.inter hΩ)).indicator (hE.inter hΩ)
  simpa only [Set.indicator_indicator] using he

theorem choose (hf : VanishesOn f) (hg : VanishesOn g) {P : Vector → Prop}
    [DecidablePred P] (hp : MeasurableSet {y | P y}) :
    VanishesOn (fun j y => if P y then f j y else g j y) := by
  refine ((hf.indicator hp).add (hg.indicator hp.compl)).congr
    (.of_forall fun j y => ?_)
  by_cases hy : P y <;> simp [hy]

end VanishesOn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
