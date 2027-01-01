module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Restrict

/-! The actual Taylor constant at arbitrary direction is the conditional prediction of the normalized Gibbs marker. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Reference Recovery.Letter
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}

open Reference Meet.Mixing
open Survey (Index span thickness shell referenceMass surface)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)
open Real
open Block (width)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m g j L : ℕ} {P : Sensor (A × Tag.Bits) 0 L} {K : Channel (width m) (A × Tag.Bits)}
    {w : List Signal.Mark} {ζ : ℝ}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "R₀" => referenceMass (K := K) (g := g) (H := H₀) Tag.mark w (Reference.Sensor.draw (reader P) ν)
local notation "V₀" => Survey.sites K Y₀ w
local notation "draw₀" => Reference.Sensor.draw (reader P) ν
local notation "W" => mean draw₀ V₀
local notation "marks" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x


open PowerSeries
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {s : ℕ} {n : ℤ}
    {S : Finset Site}

theorem same_obs (hc : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (i : Index w) (q : Entry.support K (Y₀ (w.get i)) ⊆ S) :
    (Entry.sample K (Y₀ (w.get i)) q).obs P =
      fun z => Meet.Mixing.Private.observe (reader P) V₀ (Survey.singleDraw K Y₀ w i z) := by
  let t := (Leaf.inside K Y₀ (w.get i)).trans (Survey.included K Y₀ w i)
  exact (thin_obs P hc hr q).trans (thin_obs P hc hr t).symm

theorem exact_mean (hu : Consistent U s n)
    (he : ∀ T : Finset Site, Profile.base ∘ Profile.test U s n (S := T) =
      Meet.Mixing.mean ((reader P).draw ν) T)
    (i : Index w)
    (f : (↥(Survey.support K Y₀ (w.get i)) → A × Tag.Bits) → ℝ) :
    mean draw₀ (Survey.support K Y₀ (w.get i)) f =
      W (f ∘ Meet.Reading.project (Survey.included K Y₀ w i)) := by
  rw [← he,← he,Function.comp_apply,hu (Survey.included K Y₀ w i) f]
  rfl

theorem constant (hu : Consistent U s n)
    (he : ∀ T : Finset Site, Profile.base ∘ Profile.test U s n (S := T) =
      Meet.Mixing.mean ((reader P).draw ν) T)
    (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hr : Repeated L P.read) (hζ : 0 < ζ) (i : Index w)
    (q : Entry.support K (Y₀ (w.get i)) ⊆ S) (x : X) :
    (coeff 0 ∘ Leaf.raw K Y₀ marks U s n x (w.get i)) =
      forecast ν ((Entry.sample K _ q).obs P)
        (marker P m g j (w.get i) (R₀ i)) := by
  rw [same_obs hc hr i q]
  funext o
  rw [Function.comp_apply,Leaf.raw_zero K Y₀ marks U s n x (w.get i) (he _)]
  rw [exact_mean hu he i,exact_mean hu he i,exact_mean hu he i]
  exact mass hν hc hr hζ i o

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
