module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Matrix

/-! Evaluate the two normalized templates, then identify the entire
cut program and every measured Gram entry with the physical wall
construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Equator.Rigid (axialUnit)
open Network.Eliminate (Label sampleMesh low pointVector realize)
open Network.Eliminate.Wall (Test Outer row channel)
open scoped Topology Ring
open Network.Eliminate.Origin (Middle)
open Network.Eliminate.Sample (Exterior)
open Letter.Packet.Field.Radial (System)
open Cut Network.Diagram Finset
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Word)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Cut.Lattice (wall atMark Covered)
open scoped Classical

variable {s : Shape} {κ : Type} [Fintype κ] {a b : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {R : Spacing} (τ : Spacing) {T A : ℝ} {B : ℕ} {x : Data s}
    {Q : FieldLaw 2} {Δ z : ℝ} [FiniteDimensional ℝ (low Q Δ z)]
    (e : OrthonormalBasis κ ℝ (low Q Δ z)) (c : κ → Label a b →₀ ℝ)
    (d : κ → Exterior →₀ ℝ)

abbrev diagram (Δ : ℝ) (s : Shape) :=
  scheme Δ (unitCoeff τ Δ c) (unitCoeff τ Δ d) s

omit [Fintype κ] in
theorem inside (Δ : ℝ) (i : Chain s) (j : ℕ) (h : Covered R c (wall R T B x i j))
    (g : Slot (Atom s) (Key s κ) → ℝ) (k : κ) (σ : SpinConfiguration 2) :
    Program.value (RingHom.id ℝ) (fun t => field hν R τ T B x t σ) g
      (((diagram τ c d Δ s).wall i j).inside k) =
      (inner hν R τ Δ c (wall R T B x i j) k).val
        (StatisticalMechanics.shift (Tree.anchor T x (.inr i)) σ) := by
  rw [diagram,scheme,Program.value_combine,inner,input,Eliminate.Sample.inner_apply]
  refine sum_congr rfl fun w _ => ?_
  rw [Program.value_word,product,RingHom.id_apply,← mul_assoc,coefficient,
    Eliminate.Sample.innerWord_apply hν (h k w)]
  rfl

omit [Fintype κ] in
theorem outside (Δ : ℝ) (i : Chain s) (j : ℕ) (g : Slot (Atom s) (Key s κ) → ℝ)
    (k : κ) (σ : SpinConfiguration 2) :
    Program.value (RingHom.id ℝ) (fun t => field hν R τ T B x t σ) g
      (((diagram τ c d Δ s).wall i j).outside k) =
      (outer hν R τ Δ d (wall R T B x i j) k).val
        (StatisticalMechanics.shift (Tree.anchor T x (.inr i)) σ) := by
  rw [diagram,scheme,Program.value_combine,outer,output,Eliminate.Sample.outer_apply]
  refine sum_congr rfl fun w _ => ?_
  rw [Program.value_word,product,RingHom.id_apply,← mul_assoc,
    mul_right_comm (unitCoeff τ Δ d k w.val),coefficient,mul_assoc]
  rfl

def inverseAt (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) : Key s κ → ℝ
  | (i,j,k,l) =>
    let r := wall R T B x i j
    Lattice.gate e ν (inner hν R τ Δ c r) (outer hν R τ Δ d r) k l

def raw (R : Spacing) (T : ℝ) (B : ℕ) (x : Data s) (w : Multiset (Atom s)) : ℝ :=
  ∫ σ, (w.map (fun i => field hν R τ T B x i σ)).prod ∂ν.toMeasure

def actual (R : Spacing) (T A : ℝ) (B : ℕ) (x : Data s) : ℝ :=
  Lattice.closed ν (field hν R τ T B x) (inverseAt hν τ e c d R T B x)
    ((diagram τ c d Δ s).program A B x)

theorem realizes (h : ∀ i : Chain s, ∀ j < s.2.2 i+1, Covered R c (wall R T B x i j)) :
    Lattice.Realizes hν e (inner hν R τ Δ c) (outer hν R τ Δ d) R T B x
      (field hν R τ T B x) (inverseAt hν τ e c d R T B x) (diagram τ c d Δ s) := by
  refine ⟨field_bounded hν R τ T B x,fun i σ => ?_,fun i j hj => ?_⟩
  · change (1:ℝ) * _ = _
    rw [one_mul]
    rfl
  exact ⟨inside hν τ c d Δ i j (h i j hj) _,
    outside hν τ c d Δ i j _,fun k l => rfl⟩

theorem actual_eq (hx : Tree.Fits R T A B x)
    (h : ∀ i : Chain s, ∀ j < s.2.2 i+1, Covered R c (wall R T B x i j)) :
    actual hν τ e c d R T A B x =
      Tree.read hν e (inner hν R τ Δ c) (outer hν R τ Δ d) R T A B x := by
  rw [Tree.read_eq hν e _ _ hx]
  exact Lattice.value hν e _ _ hx (realizes hν τ e c d h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Short
end
