module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Boundary.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Refinement.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Adjacent resolutions of the physical readings can be compared
by asking for localized estimates on the three types of strip
cuts. The estimate uses the length of the boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement

open Set Metric
open Refined.Cell (tile tile_mem border code code_mem pack pack_tiles algebra index Resolves)
open Refined.Parity (Tested)

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] [Fintype ι] [Fintype κ]
    {A E : Set ℂ} {D : ι → Set ℂ} {F : κ → Set ℂ} {j : ι → κ} {z : ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H}

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Reading (Detects Mesh value)
open Refined.Cell (envelope sheets Fine wide)
open Refined.Transverse (Circles)
open Refined.Valuation (Grid edge)

variable {G : Ground H} {s a b u r : ℝ} {x Ω : H}
    {f : Finset (Finset ι) → ℝ} {g : Finset (Finset κ) → ℝ}

open Boundary (Local Position Short multiplier)
open Metric Filter
open scoped Topology

theorem price (X : Finset ι) (p q : Grid ι)
    (z : ι → ℂ) (h : Position p z X a) (k : Position q z X b)
    (ha : a ≤ 2*b) (hb : b ≤ 2*a) (he : IsOpen E)
    (U : Finset ι) (hu : ∀ i ∈ X, i ∈ U ↔ z i ∈ E)
    {K : Finset ℂ} (hk : Boundary.Net (frontier E) (min a b) K)
    {C : ℝ} (hc : K.card * min a b ≤ C)
    {l : Finset ι → ℝ} (hl : Ignores X l) (hr : 0 ≤ r)
    (hp : Local p q U X l r) (hq : Local q p U X l r) {D : ℝ}
    (hd : 2*D = edge (q.project (p.energy l)) U - edge (p.project (q.energy l)) U) :
    |D| * min a b ≤ C * multiplier 40 40 * r := by
  have hh := Boundary.pair_control h k ha hb he hu hk hr hl hp hq
  rw [← hd,abs_mul,abs_of_pos two_pos] at hh
  have h₁ := mul_le_mul_of_nonneg_right hh (le_min h.pos.le k.pos.le)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (Boundary.multiplier_pos 40 40).le) hr
  linarith only [h₁,h₂]

def At (A : Set ℂ) (D : ι → Set ℂ) (F : κ → Set ℂ)
    (p q : Grid (Finset (ι ⊕ κ))) (E : Set ℂ) (l : Finset (Finset (ι ⊕ κ)) → ℝ) (r : ℝ) :=
  let B := Sum.elim D F
  let X := live A B
  let U := index A B E
  Local p q U X l r ∧ Local q p U X l r

def left (D : ι → Set ℂ) (u a : ℝ) (κ : Type*) [DecidableEq κ] [Fintype κ] :=
  lift (sheets u a D) (forget (Sum.inl : ι → ι ⊕ κ))

def right (F : κ → Set ℂ) (u b : ℝ) (ι : Type*) [DecidableEq ι] [Fintype ι] :=
  lift (sheets u b F) (forget (Sum.inr : κ → ι ⊕ κ))

def Rates (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u : ℝ)
    (D : ι → Set ℂ) (a : ℝ) (F : κ → Set ℂ) (b : ℝ) (E : Set ℂ) (r : ℝ) : Prop :=
  let A := envelope u
  let B := Sum.elim D F
  ∀ l, Tested (algebra M A B) x Ω (Cell.apart (tile A B) (3*min (a/8) (b/8))) l →
    Ignores (live A B) l → At A D F (left D u a κ) (right F u b ι) E l r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Refinement
