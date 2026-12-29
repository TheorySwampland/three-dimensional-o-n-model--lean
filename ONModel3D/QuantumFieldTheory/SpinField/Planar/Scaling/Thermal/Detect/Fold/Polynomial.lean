module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Record.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Bound

/-! Bounds for signed magnetic polynomials follow from bounds for paired
fluctuation powers, with constants for all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

variable {B : ℝ}

theorem word_bound (hν : Row β ν) (hX : Word ν n r X)
    (hB : 0 ≤ B) (hh : PairBound ν n r s B) :
    mirror ν (project X) s ≤ cost n * B := by
  obtain ⟨m,hm,i,w,hw,he⟩ := hX
  change X = word (3*r) i w at he
  subst X
  rcases project_word (3*r) i w with h | ⟨a,b,ha,hb,h⟩
  · rw [h]
    simpa [mirror] using mul_nonneg (cost_pos n).le hB
  rw [h, Shell.mirror_smul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have h₁ := count_le i 0
  have h₂ := count_le i 1
  have hu := word_le hν s i hw
  rw [ha,hb] at hu
  exact (mul_le_of_le_one_left (mirror_nonneg ..) (by norm_num : (1:ℝ)/2 ≤ 1)).trans
    (hu.trans (mul_le_mul (cost_le hm) (hh a b (by omega) (by omega)) (mirror_nonneg ..)
      (cost_pos n).le))

theorem polynomial_le (hν : Row β ν) (h : Y ∈ polynomial ν n r)
    (hY : Test (3*r) Y (.axial 0)) (hs : 3*r ≤ s)
    (hB : 0 ≤ B) (hh : PairBound ν n r s B) :
    mirror ν Y s ≤ price n * B := by
  obtain ⟨m,hm,a,Z,ha,hZ,he⟩ := h
  have hu (j : Fin m) : InBox ν s (a j • project (Z j)) :=
    ((project_local (hZ j)).enlarge hs).smul (a j)
  rw [← project_fixed hY, he, project_sum]
  simp_rw [Fold.project_smul]
  refine (sum_le hν (fun j _ => hu j)).trans ?_
  have h₁ (j : Fin m) : mirror ν (a j • project (Z j)) s ≤ (n:ℝ) * (cost n * B) := by
    rw [Shell.mirror_smul]
    exact mul_le_mul (ha j) (word_bound hν (hZ j) hB hh) (mirror_nonneg ..) (Nat.cast_nonneg n)
  refine (Finset.sum_le_sum (fun j _ => h₁ j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    price, mul_assoc (((n:ℝ)+1)^2)]
  exact mul_le_mul_of_nonneg_right (by
    have hg : (m:ℝ) ≤ n := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℝ) n]) (mul_nonneg (cost_pos n).le hB)

def PairDetection (q : ℝ) : Prop :=
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, U ≤ A →
    Earlier β ν A q r r s (.axial 0) → PairBound ν n r s (bound A q r s η)

theorem detection {q : ℝ} (h : PairDetection q) :
    Report.Detection q (.axial 0) polynomial := by
  intro n η hη
  have hp := price_pos n
  obtain ⟨k,U,hh⟩ := h n _ (div_pos hη hp)
  refine ⟨max k 3, max U 0, ?_⟩
  filter_upwards [hh] with r hr β ν hν s hs A hA he Y hY ht
  have hA' := (le_max_right U 0).trans hA
  have hu := hr β ν hν s ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hs) A
    ((le_max_left _ _).trans hA) he
  refine (polynomial_le hν hY ht ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hs)
    (by unfold bound; positivity) hu).trans_eq ?_
  unfold bound
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
