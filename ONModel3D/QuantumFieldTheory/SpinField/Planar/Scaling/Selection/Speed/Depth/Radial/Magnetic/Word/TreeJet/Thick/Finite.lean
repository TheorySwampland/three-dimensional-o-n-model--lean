module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Charges
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Residual

/-! Center the thin predictor on the true wall before passing to its finite conditional average at the thick report. -/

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
    {M : Observable}
local notation "thin" => Survey.shell m g H₀ a
local notation "thick" => Layout.sensor m N ρ j a
local notation "small" => Survey.stop m g H₀ (Prod.fst (Prod.snd a))
local notation "point" => ancestor m (small+1) (Prod.fst a)

theorem finite (P : Sensor A 0 L) (hK : Meet.Mixing.Interior K) (hr : Repeated L P.read)
    (Q : Model (↥S → A)) (hQ : ∀ x, Q.base x = entries ((reader P).draw ν) S x)
    (s : Entry.support K thin ⊆ S) (t : Entry.support K thick ⊆ S)
    (hν : IsFreeBoundaryState betaChi ν)
    (h : Room m (j^N) (diameter ρ a))
    (hg : 32 ≤ g * ρ.val) (ha : width m * (g * H₀) ≤ a.2.1)
    (hG : Test G C) (hc : 0 < C)
    (hs : DependsOn G (StatisticalMechanics.move Z (box B) : Set Site))
    (hm : Test M D) (hd : 0 < D)
    {d : ℝ} (he : Transfer.Estimate ν (Transfer.likelihood (iterate (rule hK) P small).output (H₀/2) H₀)
      (region 0 (combine (blocks m g H₀ a) L) (box (H₀/2)))
      (region 0 (combine (blocks m g H₀ a) L) (domain H₀)) d) :
    ∑ i, Q.charge (Entry.sample K thick t) i * |Q.average (Entry.sample K thick t) (Entry.sample K thin s) (forecast ν ((Entry.sample K thin s).obs P) M) i -
      forecast ν ((Entry.sample K thick t).obs P) G i| ≤ C*d + ∫ σ, |G σ - M σ| ∂ν.toMeasure := by
  have hv : (Entry.sample K thin s).Uses ↑(central m N ρ j a) :=
    (Entry.sample_uses s).mono (coe_subset.mpr (Layout.surround h hK hg ha))
  have hw : (Entry.sample K thick t).Uses (central m N ρ j a : Set Site)ᶜ := Entry.report_uses hK t
  exact finite_compare P Q hQ hw hv disjoint_compl_left (Entry.sample_positive P Q t)
    (thin_estimate P hK hr hν s he) hG hc (thin_center hs)
    (fun f => thin_exit h hg ha (hw.outside P f)) hm hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
