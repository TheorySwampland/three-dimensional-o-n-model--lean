module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Insert

/-! The marked site adds a negative leg to the group of size i and
a positive one to the group of size j. The Boolean specifies which
replica receives the positive leg. A separated mark replaces its
positive leg by a fresh sample from the central window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical

open Filter QFTInfra.Foundation
open Cloud (Stage spot tensor power atom insertAt one inner held)
open Lower (zone phase wall)
open List (replicate)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Dose)
open scoped Topology

abbrev Pick := (ℝ × Stage) × Site

def sample (Δ : ℝ) : Filter Pick :=
  phase.bind fun p => Filter.map (Prod.mk p) (Filter.principal ↑((zone Δ p.1).sites p.2.2))

theorem sample_iff {Δ : ℝ} {P : Pick → Prop} :
    (∀ᶠ q in sample Δ, P q) ↔ ∀ᶠ p in phase, ∀ l ∈ (zone Δ p.1).sites p.2.2, P (p,l) := by
  simp only [sample, eventually_bind, eventually_map, eventually_principal, Finset.mem_coe]

def price (Δ : ℝ) (a : Stage) (l : Site) := powerKernel Δ 0 (point a.2 l)

def weighted (Δ : ℝ) (p : Pick) : Dose := (price Δ p.1.2 p.2)⁻¹ • atom p.2

def core (o : Bool) (x : Dose) (i j : ℕ) :=
  if o then power x j i else power x i j

def pair (o : Bool) (x u v : Dose) (i j : ℕ) :=
  if o then tensor (u :: replicate j x) [] (replicate i x) [v]
  else tensor (replicate i x) [v] (u :: replicate j x) []

def separate (o : Bool) (x v : Dose) (i j : ℕ) := pair o x x v i j

def plane (c : ℝ) (a : Stage) := Ring.side 0 ((wall c).height a.2) false

def square (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (V : Cloud.Vector) :=
  inner ν z a.2 0 ((wall c).height a.2) V V

abbrev Form := Cloud.Vector →ₗ[ℝ] ℝ

def Bounded (ν : State) (z : UnitFn) (c K : ℝ) (a : Stage) (f : Form) :=
  ∀ V : Cloud.Vector, held (plane c a) V → (f V)^2 ≤ square ν z c a V * K

def gain (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (j : ℕ) (u v : Dose) :=
  one ν z a.2 0 ((wall c).height a.2) (u :: replicate j (spot 0 a)) []
    (v :: replicate j (spot 0 a)) []

def loss (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (i : ℕ) (v : Dose) :=
  one ν z a.2 0 ((wall c).height a.2) (replicate i (spot 0 a)) [v]
    (replicate i (spot 0 a)) [v]

def defect (ν : State) (z : UnitFn) (c : ℝ) (a : Stage) (j : ℕ) (l : Site) :=
  gain ν z c a j (atom l) (atom l) - 2 * gain ν z c a j (atom l) (spot 0 a) +
    gain ν z c a j (spot 0 a) (spot 0 a)

def splitDiff (o : Bool) (x : Dose) (i j : ℕ) (l : Site) :=
  insertAt l o (core o x i j) - separate o x (atom l) i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Vertical
end
