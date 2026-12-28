module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
import Mathlib.Tactic.Positivity

/-! Choose the comparison tolerance uniformly for every dyadic subblock
of the intact chart and all orders up to the one used in the grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average
open NonGaussian (betaChi)
open NonGaussian.Relative (block block_card duration duration_pos)
open NonGaussian.Relative.Weak (State)
open NonGaussian.Threshold (boxDensity boxDensity_pos)
open Twist.Row.Retain.Weak (Interior)
open MeasureTheory
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {R : Rotor V E} {m n s : ℕ} {D A : Finset Site} {P : Site → V}
    {C u t : ℝ}

structure Chart (D A : Finset Site) (P : Site → V) (R : Rotor V E) (m n s : ℕ)
    (C u t : ℝ) : Prop where
  subset : D ⊆ A
  nonempty : D.Nonempty
  unit : 1 ≤ C
  density : 0 < u
  tick : 0 < t
  upper : ∀ y ∈ A, (∑ z ∈ D, (State.ofGraph R.base 1 P).pair y z) ≤ C * D.card * u
  lower : ∀ y ∈ D, D.card * u ≤ C * ∑ z ∈ D, (State.ofGraph R.base 1 P).pair y z
  apart : ∀ l, s = n+(l+1) → ∀ y ∈ A, ∀ z ∈ D, (2:ℝ)^l ≤ dist z y →
    (State.ofGraph R.base 1 P).pair y z ≤ C * u
  vacuum : ∀ y ∈ A, ∀ z ∈ D, ∀ k ≤ m,
    (∑ x : Fin k → ↥D, path R (P y) (P z) (marks P x)) ≤ C * t^k *
      ((State.ofGraph R.base 1 P).pair y z + (D.card:ℝ)⁻¹ *
        ∑ i ∈ D, (State.ofGraph R.base 1 P).pair y i)

theorem chart {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hr : ρ < 3) (m n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ δ₀ →
    ∀ {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)
      (P : Site → V) (A : Finset Site), Interior ν (State.ofGraph R.base 1 P) A δ →
      ∀ s ≤ N, ∀ o : Site, block o s ⊆ A →
        Chart (block o s) A P R m n s C (boxDensity ν (2^s)) (duration ν ρ s) := by
  obtain ⟨L,hL,hl⟩ := Vacuum.local_bounds hν n
  obtain ⟨B,_,hb⟩ := Vacuum.moments hν hρ hr m
  refine ⟨max L B,hL.trans (le_max_left ..),fun N => ?_⟩
  obtain ⟨δ₁,h₁,h₁'⟩ := hl N
  obtain ⟨δ₂,h₂,h₂'⟩ := hb N
  refine ⟨_,lt_min h₁ h₂,?_⟩
  intro δ hδ hd V E _ _ _ R P A h s hs o ho
  have hu := boxDensity_pos hν (by positivity : 0 < (2:ℕ)^s)
  have ht := duration_pos hν ρ s
  have hq := h₁' hδ (le_min_iff.mp hd).1 hs h ho
  let J := State.ofGraph R.base 1 P
  refine ⟨ho,?_,hL.trans (le_max_left ..),hu,ht,?_,?_,?_,?_⟩
  · have hp : 0 < ((block o s).card:ℝ) := by rw [block_card]; positivity
    exact Finset.card_pos.mp (Nat.cast_pos.mp hp)
  · intro y hy
    exact (hq y hy).1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Nat.cast_nonneg _)) hu.le)
  · intro y hy
    exact ((hq y (ho hy)).2.1 hy).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (Finset.sum_nonneg fun _ _ => J.nonneg _))
  · intro l he y hy z hz hzy
    exact ((hq y hy).2.2 l he z hz hzy).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hu.le)
  intro y _ z hz k hk
  have hi := (h.restrict ho).mono hδ (le_min_iff.mp hd).2
  exact (h₂' R P hs hi y z hz k hk).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg ht.le _))
    (add_nonneg (J.nonneg _) (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => J.nonneg _))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
