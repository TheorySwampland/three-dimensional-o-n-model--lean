module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Satellite

/-! After shifting by the actual center the full thick sensor is inside the satellite cube, even if unused cells are counted. -/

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

theorem housed {S : Finset Site} (hK : Meet.Mixing.Interior K₀) {d : ℕ} {p y : Site}
    (ht : Layout.Room m j d) (ha : Layout.Aligned L d r p y)
    (q : Entry.support K₀ (Layout.report m j d p) ⊆ S) :
    (Entry.sample K₀ _ q).Housed P y r := by
  have he : (Entry.sample K₀ _ q).Uses (Layout.outer m j d p : Set Site) :=
    (Entry.sample_uses q).mono fun _ hx => (Layout.inputs_sides hK hx).1
  intro f σ τ hστ
  apply he.inside P f
  intro x hx
  apply hστ
  rw [Finset.mem_coe,mem_box_norm,← sub_eq_neg_add]
  exact (le_add_of_nonneg_right zero_le_one).trans (ht.raw ha hx)

def source (hν : IsFreeBoundaryState betaChi μ) (R : Spacing) (b : Book κ) (T : ℝ)
    (B : ℕ) (t : F.Tone) (u : Cut.Atom (Contact.form t)) : Observable :=
  Short.field hν R b.unit T B (scene t) u ∘ StatisticalMechanics.shift (-(site R T B (scene t) u))

theorem source_local (r : ℕ) :
    DependsOn (source hν R b T B t u) (box r : Set Site) := by
  intro σ τ he
  simp only [source,Function.comp_apply,Short.field_apply,StatisticalMechanics.shift]
  erw [neg_add_cancel,he 0 (WallGate.origin_mem _)]

theorem source_bounded : IsBoundedObservable (source hν R b T B t u) :=
  (Short.field_bounded hν R b.unit T B (scene t) u).translate _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Replace
end
