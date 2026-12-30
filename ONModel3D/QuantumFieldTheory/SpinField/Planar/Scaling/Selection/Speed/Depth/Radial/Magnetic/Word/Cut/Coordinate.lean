module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Word
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Use the measured unit of a sphere for every template leg in it.
The discretization of its center is shared by the entire chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Critical Network Diagram Eliminate
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open Finset
open scoped Classical
open Filter MeasureTheory NonGaussian Stress.Fixed
open Equator.Rigid (axialUnit)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Network.Eliminate.Wall (Test Outer)

variable {s : Shape} {κ : Type} [Fintype κ] {a b u v : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s)
    (Δ : ℝ) (c : κ → Label a b →₀ ℝ) (d : κ → Label u v →₀ ℝ)

namespace Lattice

def wall (i : Chain s) (j : ℕ) := B^j * Tree.entry R T B x (.inr i)

def atMark (i : Chain s) (j : ℕ) := sampleMesh R (wall R T B x i j)

def field : Atom s → Observable
  | .inl i => (Tree.leg hν R T (x.1 i).2.1 (x.1 i).2.2).val ∘
      StatisticalMechanics.shift (Tree.anchor T x (.inl i))
  | .inr (i,j,y,k) => fun σ =>
      (axialUnit hν (atMark R T B x i j)).val *
        (StatisticalMechanics.shift (Tree.anchor T x (.inr i)) σ
          (Collision.cell (atMark R T B x i j) y)).val k

theorem field_bounded (a : Atom s) : IsBoundedObservable (field hν R T B x a) := by
  rcases a with i | ⟨i,j,y,k⟩
  · exact (Tree.leg hν R T (x.1 i).2.1 (x.1 i).2.2).property.1.translate _
  exact ((coordinate_bounded (Collision.cell (atMark R T B x i j) y) k).smul
    (axialUnit hν (atMark R T B x i j)).val).translate _

theorem read_points (i : Chain s) (j : ℕ) (w : Word) (z : Fin w.length → Point 2)
    (σ : SpinConfiguration 2) :
    ((points i j w z).map (fun t => field hν R T B x t σ)).prod =
      spinWord (axialUnit hν) (atMark R T B x i j) w.label
        (Collision.cell (atMark R T B x i j) ∘ z)
        (StatisticalMechanics.shift (Tree.anchor T x (.inr i)) σ) := by
  rw [points,Multiset.map_map]
  rfl

def inside (r : ℕ) (k : κ) : Test r := Sample.inner hν (sampleMesh R r) r (c k)

def outside (r : ℕ) (k : κ) : Outer := Sample.outer hν (sampleMesh R r) Δ (d k)

def Covered (r : ℕ) : Prop :=
  ∀ k, ∀ w : (c k).support, ∀ i, Sample.sites (sampleMesh R r) w.val.val i ∈ box r

theorem covered (hb : b < R.val) : ∀ᶠ r in atTop, Covered R c r :=
  eventually_all.mpr fun _ => eventually_all.mpr fun w =>
    Sample.inner_sites (Eliminate.vanishing R) (Eliminate.radius_limit R) hb w.val

omit [Fintype κ] in
theorem inside_eq (i : Chain s) (j : ℕ) (h : Covered R c (wall R T B x i j))
    (g : Slot (Atom s) (Key s κ) → ℝ) (k : κ) (σ : SpinConfiguration 2) :
    Program.value (RingHom.id ℝ) (fun t => field hν R T B x t σ) g
      (((scheme Δ c d s).wall i j).inside k) =
      (inside hν R c (wall R T B x i j) k).val
        (StatisticalMechanics.shift (Tree.anchor T x (.inr i)) σ) := by
  rw [scheme,Program.value_combine,inside,Sample.inner_apply]
  refine sum_congr rfl fun w _ => ?_
  rw [Program.value_word,read_points,Sample.innerWord_apply hν (h k w)]
  rfl

omit [Fintype κ] in
theorem outside_eq (i : Chain s) (j : ℕ)
    (g : Slot (Atom s) (Key s κ) → ℝ) (k : κ) (σ : SpinConfiguration 2) :
    Program.value (RingHom.id ℝ) (fun t => field hν R T B x t σ) g
      (((scheme Δ c d s).wall i j).outside k) =
      (outside hν R Δ d (wall R T B x i j) k).val
        (StatisticalMechanics.shift (Tree.anchor T x (.inr i)) σ) := by
  rw [scheme,Program.value_combine,outside,Sample.outer_apply]
  refine sum_congr rfl fun w _ => ?_
  rw [Program.value_word,read_points,RingHom.id_apply,mul_assoc]
  rfl

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
