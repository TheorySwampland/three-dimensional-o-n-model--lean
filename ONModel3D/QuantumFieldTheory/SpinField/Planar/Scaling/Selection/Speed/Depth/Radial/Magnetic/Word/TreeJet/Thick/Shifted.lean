module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Ring

/-! Identify the true shifted forecasts with reports on the original common sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick

open Critical MeasureTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Gap.Report (Test)
open Recovery.Letter (Sensor)
open Recovery.Layer.Band (domain)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {I : Type} {Y : I → Observable}
    {G : Observable} {C D : ℝ}

open Block (width center region)
open Survey (span thickness district hub blocks)
open StatisticalMechanics (move)
open Layout (Room central diameter bias)
open Recovery.Layer.Band.Tree (combine)
variable {m j g H L N : ℕ} {a : Signal.Mark} {ρ : Spacing} {y : Site}
local notation "H₀" => thickness 4 j
local notation "Z" => center 0 L (Prod.fst a)
local notation "B" => span m g H₀ a L

open Reference
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter.Restart (Repeated)
open Recovery.Layer.Band.Tree (iterate)
open Meet.Terminal (rule)
open Selection.Return.Local.Digit.Hole (ancestor)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {S : Finset Site}
    (P : Sensor A 0 L) (hK : Meet.Mixing.Interior K) (hr : Repeated L P.read)
local notation "thin" => Survey.shell m g H₀ a
local notation "thick" => Layout.sensor m N ρ j a
local notation "small" => Survey.stop m g H₀ (Prod.fst (Prod.snd a))
local notation "point" => ancestor m (small+1) (Prod.fst a)
local notation "Y₀" => Recovery.Layer.Band.Tree.output (iterate (rule hK) P small)
local notation "scale" => Layout.depth m (j^N) (diameter ρ a)
local notation "W₀" => Recovery.Layer.Band.Tree.output (iterate (rule hK) P scale)


theorem forecast_shift (hν : IsFreeBoundaryState betaChi ν) (z : Site)
    (hy : ∀ i, Measurable (Y i)) (hg : Measurable G) :
    forecast ν (fun i => Y i ∘ StatisticalMechanics.shift z)
      (G ∘ StatisticalMechanics.shift z) = forecast ν Y G := by
  have hv : MeasurePreserving (StatisticalMechanics.shift z) ν.toMeasure ν.toMeasure :=
    (Threshold.state_of_free hν).stationary _
  have hi {V : Observable} (hV : Measurable V) :
      (∫ σ, V (StatisticalMechanics.shift z σ) ∂ν.toMeasure) = ∫ σ, V σ ∂ν.toMeasure := by
    rw [← integral_map hv.aemeasurable hV.aestronglyMeasurable,hv.map_eq]
  funext i
  exact congrArg₂ (· / ·) (hi ((hy i).mul hg)) (hi (hy i))

include hr in
theorem thin_obs (q : Entry.support K thin ⊆ S) :
    (Entry.sample K thin q).obs P =
      Transfer.placed (Survey.position point H₀) Y₀ (center 0 L (hub m g H₀ a)) := by
  funext i
  have h := Entry.sample_placed P hK hr (t := small) (u := point) (H := H₀) q 0 i
  have he : StatisticalMechanics.shift (N := 2) (- (0:Site)) = id := by
    funext σ x
    simp [StatisticalMechanics.shift]
  rw [he,Function.comp_id,sub_zero] at h
  exact h

include hr in
theorem thin_estimate (hν : IsFreeBoundaryState betaChi ν)
    (q : Entry.support K thin ⊆ S)
    (he : Transfer.Estimate ν (Transfer.likelihood Y₀ (H₀/2) H₀)
      (region 0 (combine (blocks m g H₀ a) L) (box (H₀/2)))
      (region 0 (combine (blocks m g H₀ a) L) (domain H₀)) D) :
    Transfer.Estimate ν ((Entry.sample K thin q).obs P)
      (region (center 0 L (hub m g H₀ a)) (combine (blocks m g H₀ a) L) (box (H₀/2)))
      (region (center 0 L (hub m g H₀ a)) (combine (blocks m g H₀ a) L) (domain H₀)) D := by
  rw [thin_obs P hK hr q]
  exact he.shift _ hν _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
