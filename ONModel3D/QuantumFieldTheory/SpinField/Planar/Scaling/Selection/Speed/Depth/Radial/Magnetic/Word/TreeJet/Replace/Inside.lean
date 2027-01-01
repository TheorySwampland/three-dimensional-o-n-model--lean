module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Report

/-! Identify both signed measured templates by evaluating the exact short program at the mark center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open StatisticalMechanics (move)
open Finset
open scoped Classical

local notation "Ω" => SpinConfiguration 2
variable {μ : ProbabilityMeasure Ω} {x : Site} {n r : ℕ}
    {H X Y : Observable} {C D K η : ℝ}

open Reference Network
open Network.Flow.Mark (Book)
open Network.Diagram (Chain)
open Layout (point sensor largeWall siteAt physical)
open Magnetic.Word.Geometry (Allowed scene Accurate Spaced)
open QFTInfra.Foundation (Point radius)
open Recovery.Letter (Sensor)
open Mesh.Root.Block (width)
variable {A κ : Type} [Fintype A] {m j N L B k : ℕ}
    {K₀ : Channel (width m) A} {F : Flow.Frame κ} {t : F.Tone} {b : Book κ}
    {R ρ : Spacing} {T ε ξ : ℝ} {i : Chain (Contact.form t)}
    {u : Cut.Atom (Contact.form t)} {hν : IsFreeBoundaryState betaChi μ}
local notation "R₀" => sensor m N ρ j
local notation "S₀" => box (Survey.extentBox m j)
local notation "n₀" => Cut.Lattice.wall R T B (scene t) i k


open Stress.Insertion.Radial (Word)
open Network.Diagram
open Cut (Slot Atom Key Program)

def actual (hν : IsFreeBoundaryState betaChi μ) (R : Spacing) (b : Book κ)
    (T : ℝ) (B : ℕ) (t : F.Tone) (i : Chain (Contact.form t)) (k : ℕ)
    (w : Word) (y : Fin w.length → Point 2) : Observable :=
  fun σ => ∏ a, Short.field hν R b.unit T B (scene t) (Entry.atom t i k w y a)
    (StatisticalMechanics.shift (-(Tree.anchor T (scene t) (.inr i))) σ)

theorem eval_points (b : Book κ) (w : Word) (y : Fin w.length → Point 2) (σ : Ω) :
    ((Cut.points (s := Contact.form t) i k w y).map
      (fun u => Short.field hν R b.unit T B (scene t) u
        (StatisticalMechanics.shift (-(Tree.anchor T (scene t) (.inr i))) σ))).prod =
      actual hν R b T B t i k w y σ := by
  rw [Cut.points,Multiset.map_map]
  rfl


theorem inner_eq (hν : IsFreeBoundaryState betaChi μ)
    (hc : Cut.Lattice.Covered R b.left n₀) (z : κ) :
    (Short.inner hν R b.unit b.base b.left n₀ z).val =
      ∑ w : (b.inner z).support, b.inner z w.val •
        actual hν R b T B t i k w.val.val w.val.val.point := by
  funext σ
  have he := Short.inside hν b.unit b.left b.right b.base i k hc (fun _ => 0) z
    (StatisticalMechanics.shift (-(Tree.anchor T (scene t) (.inr i))) σ)
  have hv (x : Site) : StatisticalMechanics.shift x (StatisticalMechanics.shift (-x) σ) = σ := by
    funext u
    simp [StatisticalMechanics.shift]
  rw [hv,Short.diagram,Cut.scheme,Program.value_combine] at he
  simp only [Program.value_word,RingHom.id_apply,eval_points b] at he
  rw [← he]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

theorem outer_eq (hν : IsFreeBoundaryState betaChi μ) (z : κ) :
    (Short.outer hν R b.unit b.base b.right n₀ z).val =
      ∑ w : (b.outer z).support, (b.outer z w.val * (w.val.val.scale b.base)⁻¹) •
        actual hν R b T B t i k w.val.val w.val.val.outer := by
  funext σ
  have he := Short.outside hν (R := R) (T := T) (B := B) (x := scene t)
    b.unit b.left b.right b.base i k (fun _ => 0) z
    (StatisticalMechanics.shift (-(Tree.anchor T (scene t) (.inr i))) σ)
  have hv (x : Site) : StatisticalMechanics.shift x (StatisticalMechanics.shift (-x) σ) = σ := by
    funext u
    simp [StatisticalMechanics.shift]
  rw [hv,Short.diagram,Cut.scheme,Program.value_combine] at he
  simp only [Program.value_word,RingHom.id_apply,eval_points b] at he
  rw [← he]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
