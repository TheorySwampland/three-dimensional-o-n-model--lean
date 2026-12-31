module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Issue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Fence

/-! The ports of one physical annulus. A mask selects an initial
segment of grades in each mother. Full observations may retain
arbitrarily many generations of descendants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Raw (Draw Evidence Probe Weight)
open Frontier.Letter.Physical (daughter extract common feed stopped)
open Experiment (Layout)
open Recovery.Letter (Word)
open scoped Classical

variable {B U : Type} {m : ℕ} {L : Layout m} {b : U → B}
    {x y : Draw L.region (L.State B U)} {i j : L.Index}
    {z : ↥L.nodes}


open Sensor (board parent pins children label cell pixel)
open History (Stage grade Disclosure)

variable {σ : Sensor L} {s : List (Stage (Word B m × U))}
    {T : Type} {t : T}
open Issue (one source)
open StatisticalMechanics

open Frontier.Letter.Physical (Closed)

variable {O : Finset Site} {h : ℕ} {Q : Ports (L.State B U)} {n : ℕ}

structure Mask (n : ℕ) where
  step : Option (Fin n)
  extra : Finset Site

def Mask.shows (a : Mask n) (z : Site) (i : Fin n) : Prop :=
  ∃ j, a.step = some j ∧ (i < j ∨ i = j ∧ z ∈ a.extra)

def Below (L : Layout m) (i j : L.Index) : Prop :=
  ∀ R : Finset L.Index, Closed R → i ∈ R → j ∈ R

def selectedPrefix (b : U → B) (s : List (Stage (Word B m × U))) (a : Mask s.length)
    (z : ↥L.nodes) (x y : L.State B U) : Prop :=
  extract b x (.inr z) = extract b y (.inr z) ∧
  ∀ i, a.shows z.val.2 i → History.grade s i (parent b z x) = History.grade s i (parent b z y)

structure Target (L : Layout m) (b : U → B) (s : List (Stage (Word B m × U)))
    (h : ℕ) (O : Finset Site) (Q : Ports (L.State B U)) where
  mask : Mask s.length
  root : ∀ j ∈ O, (h,j) ∈ L.nodes
  visible : ∀ x y j (hj : j ∈ O), Q.visible j x y →
    selectedPrefix b s mask ⟨(h,j),root j hj⟩ x y
  kept : ∀ x y j (hj : j ∈ O), selectedPrefix b s mask ⟨(h,j),root j hj⟩ x y →
    Q.kept j x y
  inner : ∀ x y j (hj : j ∈ O),
    (∀ i, Below L (.inr ⟨(h,j),root j hj⟩) i → x i = y i) → Q.all j x y
  outer : ∀ x y, (∀ i, (∀ j, ∀ hj : j ∈ O, ¬ Below L (.inr ⟨(h,j),root j hj⟩) i) →
    x i = y i) → ∀ j ∉ O, Q.all j x y

theorem Below.self (L : Layout m) (i : L.Index) : Below L i i := fun _ _ h => h

theorem Below.daughter (z : ↥L.nodes) (d : ↥(box m)) :
    Below L (.inr z) (daughter L z d) := fun _ hc h => hc z h d

theorem Below.trans {k : L.Index} (h : Below L i j) (g : Below L j k) :
    Below L i k := fun _ hc hi => g _ hc (h _ hc hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
