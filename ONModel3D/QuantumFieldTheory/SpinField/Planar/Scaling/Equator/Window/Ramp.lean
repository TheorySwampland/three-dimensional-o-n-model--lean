module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Iteration
import Mathlib.Tactic.Linarith

/-! A uniform bound for true-spin information with a finite
rectangular record. The radius threshold and the constant are uniform
in the location of the rectangles, including crossings of the ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy Finset
open Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian Filter

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {c : Site}
    {J P Q : Finset Site} {r : ℕ} {d : Rate} {T : Table ν}

/-- Local channel comparisons at one fixed bound on the number of
record rectangles. The entropy table can depend on the box scale. -/
def Input (ν : ProbabilityMeasure (SpinConfiguration 2)) (m : ℕ) : Prop :=
  ∃ d : Rate, ∀ᶠ r : ℕ in atTop, ∀ c : Site, ∀ K : Finset (Site × Site), K.card ≤ m →
    ∃ T : Table ν, PointBound T r d.C ∧ Step d T c r (K.biUnion Layer.rect)

def Rate.price (d : Rate) : ℝ := d.C * (2 * d.H) + 1024 * d.C ^ 2

theorem Rate.price_pos (d : Rate) : 0 < d.price := by
  have hc : 0 < d.C := by linarith [d.constant]
  have hh : 0 < d.H := by linarith [d.two]
  unfold price
  positivity

theorem Step.bound (hs : Step d T c r J) (hν : IsFreeBoundaryState betaChi ν)
    (ht : PointBound T r d.C) (hr : (2 * d.H) ^ (4 * d.p) ≤ r)
    (hp : P ⊆ move c (box r)) (hq : Disjoint Q (move c (box (2 * r))))
    (hP : Disjoint P J) (hQ : Disjoint Q J) : Layer.cmi ν J P Q ≤ d.price := by
  have h₁ : ball c r 1 = move c (box r) := by simp [ball]
  have h₂ : ball c r 2 = move c (box (2 * r)) := by
    unfold ball
    rw [show (2:ℝ) * r = ↑(2 * r) by norm_cast, Nat.floor_natCast]
  let g : Gap c r J :=
    ⟨1, 2, le_rfl, by norm_num, le_rfl, P, Q, by rw [h₁]; exact hp, by rw [h₂]; exact hq, hP, hQ⟩
  obtain ⟨n, hn, hl, hu⟩ := d.start hr
  have hw : g.width = 1 := by norm_num [Gap.width, g]
  obtain ⟨Y, _, he, hf⟩ := hs.panel hν ht n g (by rw [hw]; exact hn)
  apply (g.raw_bound T Y).trans
  have hc : 0 ≤ d.C := by linarith [d.constant]
  have hα : ratio r n ^ d.α ≤ 2 * d.H :=
    (Real.rpow_le_self_of_one_le (by linarith [hn.two]) d.small).trans hl.le
  exact add_le_add ((hf hu).trans (mul_le_mul_of_nonneg_left hα hc))
    (he.trans (div_le_self (by positivity) (by linarith [hn.power])))

theorem ramp (hν : IsFreeBoundaryState betaChi ν) (h : ∀ m, Input ν m) :
    Layer.Ramp ν := by
  intro m
  obtain ⟨d, hd⟩ := h m
  refine ⟨d.price, d.price_pos, ?_⟩
  filter_upwards [hd, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2 * d.H) ^ (4 * d.p)))] with r hr hk
  intro c K hK P Q hp hq hP hQ
  obtain ⟨T, ht, hs⟩ := hr c K hK
  exact hs.bound hν ht hk hp hq hP hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp
end
