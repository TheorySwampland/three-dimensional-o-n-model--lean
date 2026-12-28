module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Result

/-!
# Reduction to two windows with odd color counts

The sixth-moment induction needs a bound for magnetic polynomials. Fold
domination reduces a polynomial in the class to two uniform windows. For
even color counts the bound is known with a larger power. Only the
windows with odd counts of both colors remain, and they are kept as one
named statement.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open scoped Topology

open Displacement.Fold (Word word word_le count count_le polynomial skew both cost cost_pos
  cost_le price price_pos PairBound PairDetection pairDetection)
open Displacement.Report (Detection SingleBox)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s n m : ℕ}
  {A B : ℝ}

/-- Two uniform windows with odd color counts lose two powers of the radius,
with a small factor, once the bound is known at smaller differences of radii. -/
def OddDetection (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ s : ℕ, k * r ≤ s → ∀ A : ℝ, U ≤ A → Earlier ν A 2 r r s (single 0) →
      ∀ a b : ℕ, a ≤ n → b ≤ n →
        mirror ν (both ν (3 * r) (3 * r) (2 * a + 1) (2 * b + 1)) s ≤ bound A 2 r s η

/-- The induction hypothesis passes to the smaller neutral class. -/
theorem earlier_neutral {q : ℝ} {R : ℕ} (h : Earlier ν A q R r s (single 0)) :
    Earlier ν A q R r s (.axial 0) :=
  fun t l h₁ h₂ h₃ h₄ X M hX hM hm => h t l h₁ h₂ h₃ h₄ X M (Test.single hX) hM hm

theorem neutral (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) :
    PairDetection ν 2 := by
  obtain ⟨σ, C, K, hσ, hC, hK, ho, hc⟩ := WallGate.Thin.power ht
  obtain ⟨p, hp, hp'⟩ := exists_between (show (1 : ℝ) < min (3 / 2) (2 * σ) by
    rw [lt_min_iff]; constructor <;> linarith)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hp'
  have hp₀ : 0 < p := by linarith
  obtain ⟨m, hm⟩ := Displacement.Fold.momentRate_of_power hν ho hc (by linarith) hC hK hp₀ h₂
  exact pairDetection hν ht (Shell.detects hν ht) hm hp₀ h₁ (by linarith) (by linarith)

/-- One bound for all windows of even total degree. -/
def WindowBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r s : ℕ) (B : ℝ) : Prop :=
  ∀ a b : ℕ, a ≤ n → b ≤ n → Even (a + b) → mirror ν (both ν (3 * r) (3 * r) a b) s ≤ B

theorem window_bound (he : PairBound ν n r s B)
    (ho : ∀ a b : ℕ, a ≤ n → b ≤ n →
      mirror ν (both ν (3 * r) (3 * r) (2 * a + 1) (2 * b + 1)) s ≤ B) :
    WindowBound ν n r s B := by
  intro a b ha hb h
  rcases Nat.even_or_odd a with h₁ | h₁
  · obtain ⟨c, hc⟩ := h₁
    obtain ⟨d, hd⟩ := (Nat.even_add.mp h).mp ⟨c, hc⟩
    rw [show a = 2 * c by omega, show b = 2 * d by omega]
    exact he c d (by omega) (by omega)
  · obtain ⟨c, hc⟩ := h₁
    have h₂ : Odd b := by
      rw [← Nat.not_even_iff_odd, ← Nat.even_add.mp h, Nat.not_even_iff_odd]
      exact ⟨c, hc⟩
    obtain ⟨d, hd⟩ := h₂
    rw [hc, hd]
    exact ho c d (by omega) (by omega)

theorem word_bound (hν : IsFreeBoundaryState betaChi ν) (hX : Word ν n r X)
    (hB : 0 ≤ B) (hh : WindowBound ν n r s B) :
    mirror ν (project X) s ≤ cost n * B := by
  obtain ⟨m, hm, i, w, hw, he⟩ := hX
  change X = word (3 * r) i w at he
  rw [he, project, keep_word]
  split
  · next h =>
    rw [Shell.mirror_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact (mul_le_of_le_one_left (mirror_nonneg ..) (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans
      ((word_le hν s i hw).trans (mul_le_mul (cost_le hm)
        (hh _ _ ((count_le i 0).trans hm) ((count_le i 1).trans hm) h)
        (mirror_nonneg ..) (cost_pos n).le))
  · rw [show (1 / 2 : ℝ) • skew (0 : Observable) = 0 by
      funext σ; simp [skew, Displacement.Fold.flip]]
    simpa [mirror] using mul_nonneg (cost_pos n).le hB

theorem project_local (hX : X ∈ polynomial ν n r) : InBox ν (3 * r) (project X) :=
  (project_test hX).local ν

theorem word_mem (hX : Word ν n r X) (hn : 1 ≤ n) : X ∈ polynomial ν n r :=
  ⟨1, hn, fun _ => 1, fun _ => X, fun _ => by
    rw [abs_one]; exact_mod_cast hn, fun _ => hX, by simp⟩

theorem polynomial_le (hν : IsFreeBoundaryState betaChi ν) (h : Y ∈ polynomial ν n r)
    (hY : Test (3 * r) Y (single 0)) (hs : 3 * r ≤ s)
    (hB : 0 ≤ B) (hh : WindowBound ν n r s B) :
    mirror ν Y s ≤ price n * B := by
  obtain ⟨m, hm, a, Z, ha, hZ, he⟩ := h
  have hn (j : Fin m) : 1 ≤ n := (Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    exact j.elim0)).trans hm
  have hu (j : Fin m) : InBox ν s (a j • project (Z j)) :=
    ((project_local (word_mem (hZ j) (hn j))).enlarge hs).smul (a j)
  rw [← project_fixed hY, he, project_sum]
  simp_rw [project_smul]
  refine (sum_le hν (fun j _ => hu j)).trans ?_
  have h₁ (j : Fin m) : mirror ν (a j • project (Z j)) s ≤ (n : ℝ) * (cost n * B) := by
    rw [Shell.mirror_smul]
    exact mul_le_mul (ha j) (word_bound hν (hZ j) hB hh) (mirror_nonneg ..) (Nat.cast_nonneg n)
  refine (Finset.sum_le_sum (fun j _ => h₁ j)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    price, mul_assoc (((n : ℝ) + 1) ^ 2)]
  exact mul_le_mul_of_nonneg_right (by
    have hg : (m : ℝ) ≤ n := by exact_mod_cast hm
    nlinarith [Nat.cast_nonneg (α := ℝ) n]) (mul_nonneg (cost_pos n).le hB)

theorem detection (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist)
    (h : OddDetection ν) : Detection ν 2 (single 0) (polynomial ν) := by
  intro n η hη
  have hp := price_pos n
  obtain ⟨k, U, hk⟩ := neutral hν ht n _ (div_pos hη hp)
  obtain ⟨l, V, hl⟩ := h n _ (div_pos hη hp)
  refine ⟨max (max k l) 3, max (max U V) 0, ?_⟩
  filter_upwards [hk, hl] with r h₁ h₂ s hs A hA he Y hY hy
  have hA' : 0 ≤ A := (le_max_right _ _).trans hA
  have hA'' := (le_max_left _ _).trans hA
  have hs' : max k l * r ≤ s := (Nat.mul_le_mul_right _ (le_max_left _ _)).trans hs
  have h₃ := h₁ s ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hs') A
    ((le_max_left _ _).trans hA'') (earlier_neutral he)
  have h₄ := h₂ s ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hs') A
    ((le_max_right _ _).trans hA'') he
  refine (polynomial_le hν hY hy ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hs)
    (by unfold bound; positivity) (window_bound h₃ h₄)).trans_eq ?_
  unfold bound
  field_simp

/-- Quadratic control by the sixth moment, from the odd windows. -/
theorem control (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) (hs : SingleBox ν)
    (h : OddDetection ν) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, r ≤ s → Control ν A 2 r s (single 0) :=
  Report.control hν ht (by norm_num) (by norm_num) (approximation hs hν ht) (detection hν ht h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
