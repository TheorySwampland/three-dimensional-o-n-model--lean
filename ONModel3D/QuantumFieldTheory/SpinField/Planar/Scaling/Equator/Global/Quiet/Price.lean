module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Advance.Price
import Mathlib.Tactic.Linarith

/-! At any fixed number of slots every subtracted conditional
information has a radial slit. Its lower bound and the retained
straight-arm signal jointly pay for the truncated loop test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Set Real MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Loop Loop.Probe Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ProbabilityMeasure ℝ}
    {T p x a : ℝ}

theorem twin_price (hν : IsFreeBoundaryState betaChi ν)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (ht : k+2 ≤ 12*n) :
    ∃ D : ℝ, ∀ R r, 0 < r → r < R → R < 2*r →
      twin (entropy ν) (R+r) r n k ≤ D := by
  obtain ⟨d,hd,h⟩ := Price.Arc.shape (entropy ν) hn hk ht
  obtain ⟨D,hD⟩ := Price.slit_bound hν hd
  refine ⟨D,fun R r hr hR hu => ?_⟩
  obtain ⟨_,_,_,g,he⟩ := h hr ⟨hR.le,hu.le⟩
  exact he.trans_le (hD g)

theorem value_lower (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) (hn : 0 < n) :
    ∃ D : ℝ, ∀ R r, 0 < r → r < R → R < 2*r →
      -D ≤ Lattice.value (entropy ν) R r n := by
  obtain ⟨d,hd,h⟩ := Price.pole (Plane.strip hν)
  obtain ⟨D,hD⟩ := Price.slit_bound hν hd
  have hf (k : ℕ) : ∃ E : ℝ, 0 < k → k+2 ≤ 12*n →
      ∀ R r, 0 < r → r < R → R < 2*r → twin (entropy ν) (R+r) r n k ≤ E := by
    by_cases hk : 0 < k ∧ k+2 ≤ 12*n
    · obtain ⟨E,hE⟩ := twin_price hν hn hk.1 hk.2
      exact ⟨E,fun _ _ => hE⟩
    exact ⟨0,fun h₁ h₂ => (hk ⟨h₁,h₂⟩).elim⟩
  choose E hE using hf
  refine ⟨D + 2 * ∑ l ∈ Finset.Ioc (4*n) (12*n), prefixCost E (l-2),?_⟩
  intro R r hr hR hu
  obtain ⟨_,_,_,g,he⟩ := h R r hr hR hu
  have h₀ := (neg_le_neg (hD g)).trans he
  rw [Quiet.value (Plane.strip hν).site ⟨hr,by linarith only [hr,hR]⟩ hn,
    reading,neg_add,← sub_eq_add_neg]
  refine sub_le_sub h₀ (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) zero_le_two)
  intro l hl
  obtain ⟨_,hl⟩ := Finset.mem_Ioc.mp hl
  refine Finset.sum_le_sum fun k hk => ?_
  obtain ⟨hk,hk'⟩ := Finset.mem_Ioc.mp hk
  exact hE k hk (by omega) R r hr hR hu

theorem fixed_price (hν : IsFreeBoundaryState betaChi ν)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1:ℝ) 2) (hT : 0 < T)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (ha : a ∈ Ioc 0 (π/2)) (n : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s,
      |test ρ T n s (fun R r => impulse (entropy ν) R r - central (entropy ν) R r a)| ≤
        K*(1+∫ u in (0:ℝ)..T, Fixed.budget (entropy ν) p x (s+u)) :=
  fixed_of_value hν hρ hT hp hx ha n (value_lower hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
