module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Definition

/-! An edge can be charged only when its endpoint signs differ. A
product of small per-leg weights pays for every short edge at most
once in the current matching. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

def slot (Δ : ℝ) (q : Fin n → Bool) (z : Config 2 n) (b : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  if q i = q j then 0 else b i * b j * edge Δ (z i) (z j)

structure Ready (Δ C : ℝ) (P : Slice s) (b : Fin P.n → ℝ) : Prop where
  size : P.n ≤ 4
  pos : ∀ i, 0 < b i
  le : ∀ i, b i ≤ 1
  row : ∀ i, (∑ j, slot Δ P.q P.z b i j) ≤ C

structure Budget (Δ C : ℝ) (a : Sheet) (b : Fin a.n → ℝ) : Prop where
  pos : ∀ i, 0 < b i
  le : ∀ i, b i ≤ 1
  total : (∑ j, b j * mass Δ (a.z j)) ≤ 8
  row : ∀ i, (∑ j, slot Δ a.q a.z b i j) + 8 * cost Δ * mass Δ (a.z i) ≤
    C + 16 * cost Δ

def reflected (b : Fin n → ℝ) := Fin.append b b

def signs (q : Fin n → Bool) := Fin.append (fun i => !(q i)) q

def positions (a : Sheet) := Fin.append a.outer a.z

theorem slot_nonneg {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (Δ : ℝ)
    (q : Fin n → Bool) (z : Config 2 n) (i j : Fin n) : 0 ≤ slot Δ q z b i j := by
  rw [slot]
  split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg (hb i) (hb j)) (edge_nonneg ..)

theorem slot_le {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) (Δ : ℝ)
    (q : Fin n → Bool) (z : Config 2 n) (i j : Fin n) :
    slot Δ q z b i j ≤ b i * b j * edge Δ (z i) (z j) := by
  rw [slot]
  split
  · exact mul_nonneg (mul_nonneg (hb i) (hb j)) (edge_nonneg ..)
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
