module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Combine

/-! The two tables on a whole lattice. Each tile has a first table
of fixed rows and a second table with moving heights. Their restrictions
to any testing neighborhood form a sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter.Piece (Index room)
open Recovery.Letter.White (signal)
open Recovery.Letter.Window (Near)
open Block (width)
local notation "Ω" => SpinConfiguration 2

variable {E I J H : Type} [MeasurableSpace E] {q L : ℕ} {c : Site} {K d m : ℝ}

structure First (E I : Type) [MeasurableSpace E] (q : ℕ) (d K m : ℝ) (c : Site) (L : ℕ) where
  cell : Site → I → Finset Site
  label : Site → I → Index q
  weight : Site → E → I → ℝ
  inside : ∀ i j, cell i j ⊆ Recovery.Letter.Piece.room c L i (label i j)
  apart : ∀ i, Pairwise fun j k => Disjoint (cell i j) (cell i k)
  small : ∀ i j, ∀ x ∈ cell i j, ∀ z ∈ cell i j, ‖x-z‖ ≤ d * width L
  positive : ∀ i e j, 0 < weight i e j
  bound : ∀ i e j, weight i e j ≤ K*m
  measurable : ∀ i j, Measurable fun e => weight i e j

structure Second (H J : Type) (q : ℕ) (d K : ℝ) (c : Site) (L : ℕ) where
  zone : Site → H → Finset Site
  label : Site → H → Index q
  cell : Site → J → Finset Site
  parent : Site → J → H
  factor : Site → J → ℝ
  inside : ∀ i h, zone i h ⊆ Recovery.Letter.Piece.room c L i (label i h)
  apart : ∀ i, Pairwise fun h k => Disjoint (zone i h) (zone i k)
  full : ∀ i, ∀ x ∈ Block.tile c L i, ∃ h, x ∈ zone i h
  subset : ∀ i j, cell i j ⊆ zone i (parent i j)
  disjoint : ∀ i, Pairwise fun j k => Disjoint (cell i j) (cell i k)
  cover : ∀ i h, ∀ x ∈ zone i h, ∃ j, x ∈ cell i j
  small : ∀ i j, ∀ x ∈ cell i j, ∀ z ∈ cell i j, ‖x-z‖ ≤ d * width L
  bound : ∀ i j, factor i j ∈ Set.Icc 1 K

variable (A : First E I q d K m c L) (B : Second H J q d K c L)

def First.rows (X : ℝ) (i : Site) (σ : Ω) (e : E) (k : I × Fin 2) :=
  signal (A.cell i) (fun j => Real.sqrt (A.weight i e j / X)) k σ

def Second.rows (X m : ℝ) (i : Site) (σ : Ω) (e : H → unitInterval) (k : J × Fin 2) :=
  signal (B.cell i) (fun j => Real.sqrt
    (B.factor i j * (m * (1 + (e (B.parent i j) : ℝ))) / X)) k σ

theorem first_second (v : Site) (e : Near → E) :
    Sheet q d K m c L v (fun b => B.zone (v+b.val)) (fun b => B.label (v+b.val))
      (fun b => A.cell (v+b.val)) (fun b => A.label (v+b.val)) (fun b => A.weight (v+b.val) (e b))
      (fun b => B.cell (v+b.val)) (fun b => B.parent (v+b.val)) (fun b => B.factor (v+b.val)) where
  room _ := B.inside _
  apart _ := B.apart _
  full _ := B.full _
  first_room _ := A.inside _
  first_apart _ := A.apart _
  second_room _ := B.subset _
  second_apart _ := B.disjoint _
  second_full _ := B.cover _
  first_small _ := A.small _
  second_small _ := B.small _
  positive _ := A.positive _ _
  bound _ := A.bound _ _
  factor _ := B.bound _

theorem rows_together {U : Type} (g : U → H → unitInterval) (X : ℝ) (i : Site) (σ : Ω) :
    Draw.together (A.rows X) (fun i σ e => B.rows X m i σ (g e)) i σ =
      fun e k => rowSignal X m (A.cell i) (B.cell i) (B.parent i) (A.weight i e.1)
        (B.factor i) (g e.2) k σ := by
  funext e k
  rcases k with ⟨a | b,k⟩
  · rfl
  · rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
