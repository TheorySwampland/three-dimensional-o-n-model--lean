module

public import UniqueCFT.Geometry.Pulse.Short.Clear
public import UniqueCFT.Geometry.Pulse.Short.Retreat
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith

/-! Guarded rail pairs at diameter two. The price is only quoted for
an actual downward move, with rooms tested on its initial pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Pulse.Short MeasureTheory

abbrev Pair (L : ℝ) := Rails.GuardedPair 2 L

variable {L : ℝ}

def flat (hL : 0 ≤ L) : Pair L :=
  ⟨Rails.flat two_pos hL, Rails.guarded_flat two_pos hL⟩

def meet (i j : Pair L) : Pair L :=
  ⟨i.val.smaller j.val, i.property.smaller j.property⟩

theorem meet_left (i j : Pair L) : meet i j ≤ i := i.val.smaller_left j.val

theorem meet_right (i j : Pair L) : meet i j ≤ j := i.val.smaller_right j.val

theorem le_meet {i j u : Pair L} (hi : u ≤ i) (hj : u ≤ j) : u ≤ meet i j :=
  ⟨fun x => le_min (hi.1 x) (hj.1 x), fun x => max_le (hi.2 x) (hj.2 x)⟩

def area (i j : Pair L) : ℝ :=
  (∫ x, j.val.g x - i.val.g x) + (∫ x, i.val.k x - j.val.k x)

structure Clearance (i j : Pair L) (ρ s : ℝ) : Prop where
  le : i ≤ j
  upper : ∀ x ∈ tsupport (j.val.g - i.val.g), Room j.val 128 ρ s x
  lower : ∀ x ∈ tsupport (i.val.k - j.val.k), Room j.val.swap 128 ρ s x

/-- A local quote is required only at dyadic widths. No bound on the
price of a move with zero clearance is assumed. -/
structure Ledger (G : ℝ → ℝ) where
  cost : ∀ {L : ℝ}, Pair L → Pair L → ℝ
  nonneg : ∀ {L : ℝ} {i j : Pair L}, i ≤ j → 0 ≤ cost i j
  add : ∀ {L : ℝ} {i j u : Pair L}, i ≤ j → j ≤ u → cost i u = cost i j + cost j u
  positive : ∀ ρ, 0 ≤ G ρ
  quote : ∀ {L ρ s : ℝ} {i j : Pair L}, 0 < ρ → 0 < s →
    (∃ m : ℤ, ρ = 2 * 2 ^ m) → Clearance i j ρ s →
    cost i j ≤ G ρ / (s * ρ) * area i j

namespace Ledger

variable {G : ℝ → ℝ} (b : Ledger G) {i j u : Pair L}

def Signed (i j : Pair L) (v : ℝ) : Prop :=
  ∀ u : Pair L, u ≤ i → u ≤ j → v = b.cost u i - b.cost u j

/-- The two endpoint margins and the recovery depth are fixed at a
given accuracy, before the period is chosen. -/
def Line (z : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A D L₀ : ℝ, 0 < A ∧ 0 < D ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ i : Pair L, i ≤ flat i.val.length →
    (∀ x : ℝ, A ≤ x → x ≤ L - A → 2 + D ≤ i.val.k x) →
    (z - δ) * L ≤ b.cost i (flat i.val.length)

theorem self (i : Pair L) : b.cost i i = 0 := by
  linarith only [b.add (i := i) le_rfl le_rfl]

theorem mono (h : u ≤ i) (h' : i ≤ j) : b.cost i j ≤ b.cost u j := by
  rw [b.add h h']
  exact le_add_of_nonneg_left (b.nonneg h)

theorem abs_le {v B : ℝ} (h : b.Signed i j v)
    (hi : b.cost (meet i j) i ≤ B) (hj : b.cost (meet i j) j ≤ B) : |v| ≤ B := by
  rw [h _ (meet_left _ _) (meet_right _ _)]
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (b.nonneg (meet_right i j))).trans hi,
    (sub_le_self _ (b.nonneg (meet_left i j))).trans hj⟩

theorem step {ρ s B : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hd : ∃ m : ℤ, ρ = 2 * 2 ^ m)
    (hc : Clearance i j ρ s) (ha : area i j ≤ B) :
    b.cost i j ≤ G ρ / (s * ρ) * B :=
  (b.quote hρ hs hd hc).trans
    (mul_le_mul_of_nonneg_left ha (div_nonneg (b.positive _) (mul_pos hs hρ).le))

theorem sum (i : Pair L) (f : ℕ → Drop L) (n : ℕ) :
    b.cost (Drop.run i f n) i =
      ∑ j ∈ Finset.range n, b.cost (Drop.run i f (j + 1)) (Drop.run i f j) := by
  induction n with
  | zero => exact (b.self i).trans (Finset.sum_range_zero _).symm
  | succ n ih =>
    rw [b.add (Drop.run_anti i f (Nat.le_succ n)) (Drop.run_le i f n),
      Finset.sum_range_succ, ih, add_comm]

end Ledger

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
