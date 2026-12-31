module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Layers
import Mathlib.Tactic.Linarith

/-! One signed local reading contains a conditional information
difference and the corresponding four relative entropies. Each of
its three open regions requires at most twelve further circles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section

open Set Metric
open Refined.Cell (tile code index Resolves pack algebra anchor envelope)
open Refined.Refinement (live mem_live forget lift up)
open Refined.Valuation (Grid Strips)
open Refined.Boundary (band keep Slot Window)

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {V A B E F U : Set ℂ} {z c : ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {S T X Y : Finset (Finset ι)} {i : Finset ι}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {a b r s u : ℝ} {n m : ℕ}

variable {p q : Grid (Finset ι)} {h : Strips (Finset ι)} {k : ℕ}

open Refined.Parity (Tested Represents)
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open Corner.Mix (reading)

variable {f : Finset (Finset ι) → ℝ}

def charge (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (U A B : Set ℂ) : ℝ :=
  (chargeAt x (M U) (M (U ∪ B)) (M A)).toReal -
  (chargeAt Ω (M U) (M (U ∪ B)) (M A)).toReal +
    (Corner.Mix.reading (M (U ∪ A)) x Ω + Corner.Mix.reading (M (U ∪ B)) x Ω - Corner.Mix.reading (M U) x Ω -
      Corner.Mix.reading (M (U ∪ A ∪ B)) x Ω)

theorem value (w : Cell.Chart M V D) (h : Represents (algebra M V D) x Ω f S X Y)
    (hu : Mark V D S U) (ha : Mark V D X A) (hb : Mark V D Y B) :
    Valuation.four f S X Y = charge M x Ω U A B := by
  rw [Represents] at h
  rw [h]
  simp only [Parity.changeAt,Valuation.observed,Valuation.four,Parity.cost,
    hu.eq w,ha.eq w,(hu.union ha).eq w,(hu.union hb).eq w,((hu.union ha).union hb).eq w,charge]

def distance (a b : ℝ) : ℝ := 3*min (a/8) (b/8)
def size (a b : ℝ) : ℝ := 20*max a b

structure Cut (V E : Set ℂ) (a b : ℝ) (U A B : Set ℂ) : Prop where
  open₀ : IsOpen U
  open₁ : IsOpen A
  open₂ : IsOpen B
  inside : U ∪ A ∪ B ⊆ V
  support₀ : Support V E a b 12 U
  support₁ : Support V E a b 12 A
  support₂ : Support V E a b 12 B
  left : Disjoint U A
  right : Disjoint U B
  far : ∀ z ∈ A, ∀ v ∈ B, distance a b ≤ dist z v
  small : ∀ z ∈ U ∪ A ∪ B, ∀ v ∈ U ∪ A ∪ B, dist z v ≤ size a b

def Bound (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (V E : Set ℂ) (a b r : ℝ) : Prop :=
  ∀ U A B, Cut V E a b U A B → |charge M x Ω U A B| ≤ r

def Narrow (V : Set ℂ) (D : ι → Set ℂ) (a b : ℝ) (S : Finset (Finset ι)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ z ∈ tile V D i, ∀ v ∈ tile V D j, dist z v ≤ size a b

omit [Fintype ι] in
theorem Narrow.mono (h : Narrow V D a b S) (k : T ⊆ S) : Narrow V D a b T :=
  fun i hi j hj => h i (k hi) j (k hj)

theorem Bound.four (h : Bound M x Ω V E a b r) (w : Cell.Chart M V D)
    (t : Tested (algebra M V D) x Ω (Cell.apart (tile V D) (distance a b)) f)
    (hu : Named V D E a b 12 S) (ha : Named V D E a b 12 X) (hb : Named V D E a b 12 Y)
    (hc : Valuation.Cut (Cell.apart (tile V D) (distance a b)) (fun _ => True) S X Y)
    (hs : Narrow V D a b (S ∪ X ∪ Y)) :
    |Valuation.four f S X Y| ≤ r := by
  obtain ⟨U,hu,hu'⟩ := hu
  obtain ⟨A,ha,ha'⟩ := ha
  obtain ⟨B,hb,hb'⟩ := hb
  have k := (hu.union ha).union hb
  rw [value w (t.reads hc).1 hu ha hb]
  exact h U A B ⟨hu.resolves.opened,ha.resolves.opened,hb.resolves.opened,k.resolves.inside,
    hu',ha',hb',hu.disjoint ha w hc.left,hu.disjoint hb w hc.right,ha.far hb w hc.apart,
    k.near k w hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Section
