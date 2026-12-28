module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Piece
public import Mathlib.Analysis.Normed.Module.Basic

/-! Assemble all cut products, including signed template integrals, with
the graph weight reserved in a single operator bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries

variable {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Signed template integration and summation over cuts and indices.
The domain need only contain the actual products and all fixed
coefficient functions. It need not contain arbitrary functions on
the set of continuous template positions. -/
structure Assembly (T : Type*) [NormedAddCommGroup T] [NormedSpace ℝ T] where
  Ω : Type
  piece : Ω → Piece
  domain : Submodule ℝ (Ω → ℝ)
  collect : domain →ₗ[ℝ] T
  coefficient : ℕ → domain
  predicted : domain
  actual : domain
  graded : ∀ i x, (coefficient i).val x = coeff i (piece x).series
  ring : ∀ x, predicted.val x = (piece x).prediction
  field : ∀ x, actual.val x = (piece x).actual

namespace Assembly

variable {A : Assembly T} {C r δ : ℝ} {m : ℕ}

/-- The weighted total variation of the cut expansion, and the
product of the entry bounds, are estimated independently. -/
def Bounded (A : Assembly T) (C : ℝ) : Prop :=
  (∀ x, (A.piece x).cost ≤ C) ∧
  ∀ (h : A.domain) (d : ℝ), 0 ≤ d → (∀ x, |h.val x| ≤ d) → ‖A.collect h‖ ≤ C * d

def readout (A : Assembly T) (m : ℕ) := ∑ i ∈ range (m+1), A.collect (A.coefficient i)

def prediction (A : Assembly T) := A.collect A.predicted
def target (A : Assembly T) := A.collect A.actual

theorem Bounded.compare (h : A.Bounded C) (hc : 0 ≤ C)
    (hr : 1 ≤ r) (hd : (r⁻¹) ^ (m+1) ≤ δ) (hu : δ ≤ 1)
    (ha : ∀ x, (A.piece x).Accurate m r δ) :
    ‖A.readout m - A.prediction‖ ≤ C ^ 2 * δ := by
  have h₀ := (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)) _).trans hd
  rw [readout, ← map_sum, prediction, ← map_sub, sq, mul_assoc, mul_comm C δ]
  apply h.2 _ _ (mul_nonneg h₀ hc)
  intro x
  have hs : ((∑ i ∈ range (m+1), A.coefficient i : A.domain) : A.Ω → ℝ) x =
      WordJet.read m (A.piece x).series := by
    simp only [Submodule.coe_sum, Finset.sum_apply, A.graded, WordJet.read]
  change |((∑ i ∈ range (m+1), A.coefficient i : A.domain) : A.Ω → ℝ) x -
    A.predicted.val x| ≤ _
  rw [hs, A.ring]
  exact ((A.piece x).read_bound (ha x) hr hd hu).trans (mul_le_mul_of_nonneg_left
    (h.1 x) h₀)

theorem Bounded.recover (h : A.Bounded C) (hc : 0 ≤ C) (hd : 0 < δ) (hu : δ ≤ 1)
    (ha : ∀ x, (A.piece x).Recovered δ) :
    ‖A.prediction - A.target‖ ≤ C ^ 2 * δ := by
  rw [prediction, target, ← map_sub, sq, mul_assoc, mul_comm C δ]
  apply h.2 _ _ (mul_nonneg hd.le hc)
  intro x
  change |A.predicted.val x - A.actual.val x| ≤ _
  rw [A.ring, A.field]
  exact ((A.piece x).recovery_bound (ha x) hd hu).trans
    (mul_le_mul_of_nonneg_left (h.1 x) hd.le)

end Assembly

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
