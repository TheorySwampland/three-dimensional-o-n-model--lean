module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Polynomial.Parity
import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Approximation.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Polynomial

/-! A bound on uniform window pairs of odd total degree suffices for
all bounded-complexity magnetic polynomials in the doubly odd sector.
The pair and the polynomial are evaluated at the same mirror radius. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open MeasureTheory Filter QuantumFieldTheory.SpinField.Planar
open Stress.Fixed Stress.Fixed.Construction.Displacement
open Scaling.Thermal
open Shell (mirror mirror_nonneg)
open Fold (cost cost_le cost_pos price price_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {β B : ℝ}
    {n r s : ℕ} {X Y : Observable}

private theorem word_bound (hν : Detect.Row β ν) (hX : Fold.Word ν n r X)
    (hB : 0 ≤ B) (hh : ∀ a b : ℕ, a ≤ n → b ≤ n → _root_.Odd (a+b) →
      mirror ν (Fold.both ν (3*r) (3*r) a b) s ≤ B) :
    mirror ν (project X) s ≤ cost n * B := by
  obtain ⟨m,hm,i,w,hw,he⟩ := hX
  change X = Fold.word (3*r) i w at he
  subst X
  rcases project_word (3*r) i w with h | ⟨ho,h⟩
  · rw [h]
    simpa [mirror] using mul_nonneg (cost_pos n).le hB
  rw [h, Shell.mirror_smul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hp := hh _ _ ((Fold.count_le i 0).trans hm) ((Fold.count_le i 1).trans hm) ho
  exact (mul_le_of_le_one_left (mirror_nonneg ..) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    ((Detect.Displacement.Fold.word_le hν s i hw).trans
      (mul_le_mul (cost_le hm) hp (mirror_nonneg ..) (cost_pos n).le))

theorem polynomial_le (hν : Detect.Row β ν) (h : Y ∈ Fold.polynomial ν n r)
    (hY : Test (3*r) Y) (hs : 3*r ≤ s) (hB : 0 ≤ B)
    (hh : ∀ a b : ℕ, a ≤ n → b ≤ n → _root_.Odd (a+b) →
      mirror ν (Fold.both ν (3*r) (3*r) a b) s ≤ B) :
    mirror ν Y s ≤ price n * B := by
  obtain ⟨m,hm,a,Z,ha,hZ,he⟩ := h
  have hu (j : Fin m) : InBox ν s (a j • project (Z j)) :=
    ((project_local (hZ j)).enlarge hs).smul (a j)
  rw [← project_fixed hY, he, project_sum]
  simp_rw [project_smul]
  refine (Detect.Displacement.sum_le hν (fun j _ => hu j)).trans ?_
  have h₁ (j : Fin m) : mirror ν (a j • project (Z j)) s ≤ (n:ℝ) * (cost n * B) := by
    rw [Shell.mirror_smul]
    exact mul_le_mul (ha j) (word_bound hν (hZ j) hB hh) (mirror_nonneg ..) (Nat.cast_nonneg n)
  refine (Finset.sum_le_sum (fun j _ => h₁ j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    price, mul_assoc (((n:ℝ)+1)^2)]
  exact mul_le_mul_of_nonneg_right (by
    have hg : (m:ℝ) ≤ n := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℝ) n]) (mul_nonneg (cost_pos n).le hB)

theorem detection (hν : Detect.Row β ν) (hp : PairDetection β ν) : Detection β ν := by
  intro n η hη
  have hc := price_pos n
  obtain ⟨k,U,hk⟩ := hp n _ (div_pos hη hc)
  refine ⟨max k 3,U,?_⟩
  filter_upwards [hk] with r hr s hs A hA hu he Y hY ht
  have hh := hr s ((Nat.mul_le_mul_right r (le_max_left _ _)).trans hs) A hA hu he
  have hw := Direction.weight_nonneg ν true r s
  refine (polynomial_le hν hY ht ((Nat.mul_le_mul_right r (le_max_right _ _)).trans hs)
    (by positivity) hh).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
