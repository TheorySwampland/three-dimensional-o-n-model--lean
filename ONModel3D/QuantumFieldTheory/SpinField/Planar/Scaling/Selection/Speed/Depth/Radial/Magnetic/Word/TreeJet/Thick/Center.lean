module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Inner

/-! The full thin district, including unused cells, lies inside the hidden center of the thicker report. -/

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


theorem contained (h : Room m (j^N) (diameter ρ a))
    (hg : 32 ≤ g * ρ.val) (ha : width m * (g * H₀) ≤ a.2.1) :
    district m g H₀ a H₀ ⊆ central m N ρ j a := by
  have hg₀ : 0 < (g:ℝ) := pos_of_mul_pos_left (by linarith only [hg] : 0 < g*ρ.val) ρ.property.le
  intro x hx
  refine h.within ?_
  have hd := Survey.district_distance h.base (Nat.cast_pos.mp hg₀)
    (Room.positive j) ha hx
  have hs := mul_le_mul_of_nonneg_left hd ρ.property.le
  have ht := mul_le_mul_of_nonneg_right hg (norm_nonneg (x-a.1))
  have hu : ρ.val * a.2.1 < (diameter ρ a:ℝ)+1 := Nat.lt_floor_add_one _
  linarith only [hs,ht,hu,Layout.diameter_pos h]

theorem shift_inside {x : Site} {k : ℕ} :
    x ∈ region (center 0 L (hub m g H a)) (combine (blocks m g H a) L) (box k) ↔
    x ∈ region 0 L (district m g H a k) :=
  Transfer.shift_region.symm.trans (Survey.pull_dom a L m g H k x)

theorem thin_center (hs : DependsOn G (StatisticalMechanics.move Z (box B) : Set Site)) :
    DependsOn G (region (center 0 L (hub m g H₀ a))
      (combine (blocks m g H₀ a) L) (box (H₀/2)) : Set Site) :=
  hs.mono fun _ hx => shift_inside.mpr (Survey.core_inside hx)

theorem thin_exit (h : Room m (j^N) (diameter ρ a))
    (hg : 32 ≤ g * ρ.val) (ha : width m * (g * H₀) ≤ a.2.1)
    (hs : DependsOn G (region 0 L (central m N ρ j a) : Set Site)ᶜ) :
    DependsOn G (region (center 0 L (hub m g H₀ a))
      (combine (blocks m g H₀ a) L) (domain H₀) : Set Site)ᶜ := by
  apply hs.mono
  intro x hx he
  apply hx
  exact Block.region_mono ((Survey.district_mono m g H₀ a (Nat.sub_le H₀ 4)).trans
    (contained h hg ha)) (shift_inside.mp he)

theorem thick_center (h : Room m (j^N) (diameter ρ a))
    (hg : 32 ≤ g * ρ.val) (ha : width m * (g * H₀) ≤ a.2.1)
    (hs : DependsOn G (StatisticalMechanics.move Z (box B) : Set Site)) (y : Site) :
    DependsOn (G ∘ StatisticalMechanics.shift (-y))
      (region (bias m (j^N) (diameter ρ a) L a.1 y)
        (combine (Layout.cell m (j^N) (diameter ρ a)) L)
        (box (Layout.reach m (j^N) (diameter ρ a)/2)) : Set Site) := by
  intro σ τ he
  refine hs fun x hx => he _ ?_
  rw [← sub_eq_neg_add]
  exact Layout.lifted.mpr (Block.region_mono
    ((Survey.district_mono m g H₀ a (Nat.div_le_self H₀ 2)).trans (contained h hg ha))
    (Survey.core_inside hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick
end
