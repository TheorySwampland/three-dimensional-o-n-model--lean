module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph.Piece

/-! Signed template integrals preserve coefficient and comparison
estimates with one fixed cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph

open WordJet Filter Finset

open PowerSeries Real

/-- A single template entry is a signed integral of ordinary words.
The same linear functional acts on each coefficient, on the stationary
last-ring reading and on the true magnetic moment. -/
structure Average where
  Ω : Type
  word : Ω → Slot
  domain : Submodule ℝ (Ω → ℝ)
  integral : domain →ₗ[ℝ] ℝ
  coefficient : ℕ → domain
  predicted : domain
  actual : domain
  graded : ∀ i x, (coefficient i).val x = coeff i (word x).series
  ring : ∀ x, predicted.val x = (word x).prediction
  field : ∀ x, actual.val x = (word x).actual

namespace Average

variable {A : Average} {K r d : ℝ} {m : ℕ}

def slot (A : Average) (K : ℝ) : Slot where
  series := PowerSeries.mk fun j => A.integral (A.coefficient j)
  prediction := A.integral A.predicted
  actual := A.integral A.actual
  cost := K

/-- Here K includes the total variation and a bound on the length
of the words used to define an entry of the fixed template. -/
structure Bounded (A : Average) (K : ℝ) : Prop where
  one : ∀ x, 1 ≤ (A.word x).cost
  variation : ∀ (h : A.domain) (d : ℝ), 0 ≤ d →
    (∀ x, |h.val x| ≤ d * (A.word x).cost) → |A.integral h| ≤ d*K

theorem Bounded.uniform (h : A.Bounded K) (u : A.domain)
    (hd : 0 ≤ d) (hu : ∀ x, |u.val x| ≤ d) : |A.integral u| ≤ d*K :=
  h.variation u d hd fun x => (hu x).trans (le_mul_of_one_le_right hd (h.one x))

theorem Bounded.coefficient (h : A.Bounded K) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hc : ∀ x, |coeff m (A.word x).series| * r ≤ d * (A.word x).cost) :
    |coeff m (A.slot K).series| * r ≤ d * K := by
  have he := h.variation (r • A.coefficient m) d hd (fun x => by
    change |r * (A.coefficient m).val x| ≤ _
    rw [abs_mul, abs_of_nonneg hr, A.graded, mul_comm]
    exact hc x)
  simpa only [slot, coeff_mk, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr,
    mul_comm r] using he

theorem Bounded.zero (h : A.Bounded K)
    (hz : ∀ x, |coeff 0 (A.word x).series| ≤ (A.word x).cost / 2) :
    |coeff 0 (A.slot K).series| ≤ (A.slot K).cost / 2 := by
  have he := h.coefficient (m := 0) zero_le_one (by norm_num : (0:ℝ) ≤ 1/2) (fun x => by
    rw [mul_one, one_div, inv_mul_eq_div]
    exact hz x)
  rwa [mul_one, one_div, inv_mul_eq_div] at he

theorem Bounded.compare (h : A.Bounded K) (hd : 0 ≤ d)
    (hc : ∀ x, |(A.word x).prediction - WordJet.read m (A.word x).series| ≤ d) :
    |(A.slot K).prediction - WordJet.read m (A.slot K).series| ≤ d*K := by
  simp only [slot, WordJet.read, coeff_mk, ← map_sum, ← map_sub]
  apply h.uniform _ hd
  intro x
  change |A.predicted.val x - ((∑ i ∈ range (m+1), A.coefficient i : A.domain) :
    A.Ω → ℝ) x| ≤ _
  simp only [A.ring, Submodule.coe_sum, Finset.sum_apply, A.graded]
  exact hc x

theorem Bounded.restore (h : A.Bounded K) (hd : 0 ≤ d)
    (hc : ∀ x, |(A.word x).prediction| ≤ (A.word x).cost ∧
      |(A.word x).actual - (A.word x).prediction| ≤ d) :
    |(A.slot K).prediction| ≤ K ∧ |(A.slot K).actual - (A.slot K).prediction| ≤ d*K := by
  constructor
  · have he := h.variation A.predicted 1 zero_le_one (fun x => by
      rw [A.ring, one_mul]; exact (hc x).1)
    exact he.trans_eq (one_mul _)
  change |A.integral A.actual - A.integral A.predicted| ≤ _
  rw [← map_sub]
  apply h.uniform _ hd
  intro x
  change |A.actual.val x - A.predicted.val x| ≤ _
  rw [A.field, A.ring]
  exact (hc x).2

end Average

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Graph
