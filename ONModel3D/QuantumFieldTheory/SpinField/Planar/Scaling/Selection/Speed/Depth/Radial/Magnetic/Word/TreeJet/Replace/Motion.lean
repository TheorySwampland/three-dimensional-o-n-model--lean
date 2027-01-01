module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Housed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Trace

/-! The relative motion of a displaced site sends its source to the mark frame. The independent product of all private samples moves by that same translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open StatisticalMechanics (move)
open Meet.Marker (word mix rest)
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

variable (h : Entry.Context K₀ N R ρ b t j ε)
    (hk : k < (Contact.form t).2.2 i+1)
    (P : Sensor A 0 L)

local notation "F₀" => Report A m N ρ b t j

open Magnetic.Word.Geometry (site)
open Layout (diameter)
local notation "U₀" => R₀ (point b t j u)
local notation "w₀" => largeWall ρ b T t u
local notation "y₀" => siteAt R T B t u
abbrev Pattern := Stress.Insertion.Radial.Word

variable {w : Pattern} {p : Fin w.length → Point 2}
    {s : Set Site} {c₀ : ℕ}
    {P h} (a : Entry.Family K₀ j c₀ (box (Survey.extentBox m j)) s (Entry.template m N ρ b t j i k w p))
    {f : Report A m N ρ b t j}
local notation "u₁" => Entry.atom t i k w p
local notation "y₁" => fun l => siteAt R T B t (u₁ l)
local notation "z₁" => fun l => (y₁ l) - physical T B t i
local notation "r₁" => fun l => largeWall ρ b T t (u₁ l)
local notation "source₁" => fun l => source hν R b T B t (u₁ l)

theorem source_shift (hν : IsFreeBoundaryState betaChi μ) (b : Book κ)
    (R : Spacing) (T : ℝ) (B : ℕ) (t : F.Tone) (i : Chain (Contact.form t))
    (u : Cut.Atom (Contact.form t)) :
    relocate (siteAt R T B t u - physical T B t i) (source hν R b T B t u) =
    Short.field hν R b.unit T B (scene t) u ∘
      StatisticalMechanics.shift (-(Tree.anchor T (scene t) (.inr i))) := by
  funext σ
  apply congrArg (Short.field hν R b.unit T B (scene t) u)
  funext x
  simp only [StatisticalMechanics.shift,siteAt,physical]
  exact congrArg σ (by abel)

theorem actual_eq (hν : IsFreeBoundaryState betaChi μ) :
    actual hν R b T B t i k w p =
      word univ (localize z₁ (fun l => source hν R b T B t (u₁ l))) := by
  funext σ
  exact prod_congr rfl fun l _ => (congrFun (source_shift hν b R T B t i (u₁ l)) σ).symm

theorem sample_shift {J : Type} [Fintype J] (Y : Kernel (↥S₀ → A) J)
    (P : Sensor A 0 L) (z x : Site) (v : J → ℝ) :
    relocate (x-z) (Y.shifted P x v) = Y.shifted P z v := by
  funext σ
  apply congrArg (Y.value P v)
  funext y
  simp only [StatisticalMechanics.shift]
  exact congrArg σ (by abel)

theorem sample_eq (P : Sensor A 0 L) (f : F₀) :
    a.read.shifted P (physical T B t i) (fun y => ∏ l, f (u₁ l) (y l)) =
      word univ (localize z₁ (fun l => (Entry.sample K₀ _ (a.item l).within).shifted
        P (y₁ l) (f (u₁ l)))) := by
  funext σ
  rw [Kernel.shifted,Function.comp_apply,Entry.Family.value P a (fun l => f (u₁ l)),Finset.prod_apply]
  exact prod_congr rfl fun l _ =>
    (congrFun (sample_shift (Entry.sample K₀ _ (a.item l).within) P
      (physical T B t i) (y₁ l) (f (u₁ l))) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
