module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Parity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Bound

/-!
# Reduction of the entire polynomial class to uniform even windows
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


variable {B : ℝ}

theorem project_local (hX : Word ν n r X) : InBox ν (3*r) (project X) := by
  obtain ⟨hc,hs⟩ := Report.Expansion.word_properties hX
  obtain ⟨m,_,i,w,_,he⟩ := hX
  change X = word (3*r) i w at he
  subst X
  rcases project_word (3*r) i w with h | ⟨_,_,_,_,h⟩
  · rw [h]
    exact .const _ _ 0
  rw [h]
  have hf : Continuous (flip (word (3*r) i w)) :=
    hc.comp (continuous_pi fun x => continuous_apply (M x))
  refine inBox_bounded ν (.of_continuous (continuous_const.smul (hc.sub hf))) ?_
  intro σ τ hh
  have ht : word (3*r) i w (σ ∘ M) = word (3*r) i w (τ ∘ M) :=
    hs (fun x hx => hh _ (M_mem.mpr hx))
  simp only [skew, Pi.smul_apply, Pi.sub_apply, hs hh, flip, ht]

def cost (n : ℕ) := (2*((n:ℝ)+1))^n

theorem cost_pos (n : ℕ) : 0 < cost n := by unfold cost; positivity

theorem cost_le (hm : m ≤ n) : (2*(n:ℝ))^m ≤ cost n := by
  exact (pow_le_pow_left₀ (by positivity : 0 ≤ 2*(n:ℝ))
    (by linarith : 2*(n:ℝ) ≤ 2*((n:ℝ)+1)) m).trans
    (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hm)

def PairBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r s : ℕ) (B : ℝ) :=
  ∀ a b : ℕ, a ≤ n → b ≤ n → mirror ν (both ν (3*r) (3*r) (2*a) (2*b)) s ≤ B

theorem word_bound (hν : IsFreeBoundaryState betaChi ν) (hX : Word ν n r X)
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

def price (n : ℕ) := ((n:ℝ)+1)^2 * cost n

theorem price_pos (n : ℕ) : 0 < price n := mul_pos (by positivity) (cost_pos n)

theorem polynomial_le (hν : IsFreeBoundaryState betaChi ν) (h : Y ∈ polynomial ν n r)
    (hY : Test (3*r) Y (.axial 0)) (hs : 3*r ≤ s)
    (hB : 0 ≤ B) (hh : PairBound ν n r s B) :
    mirror ν Y s ≤ price n * B := by
  obtain ⟨m,hm,a,Z,ha,hZ,he⟩ := h
  have hu (j : Fin m) : InBox ν s (a j • project (Z j)) :=
    ((project_local (hZ j)).enlarge hs).smul (a j)
  rw [← project_fixed hY, he, project_sum]
  simp_rw [project_smul]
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

def PairDetection (ν : ProbabilityMeasure (SpinConfiguration 2)) (q : ℝ) : Prop :=
  ∀ n : ℕ, ∀ η : ℝ, 0 < η → ∃ k : ℕ, ∃ U : ℝ, ∀ᶠ r : ℕ in atTop,
    ∀ s : ℕ, k*r ≤ s → ∀ A : ℝ, U ≤ A →
    Earlier ν A q r r s (.axial 0) → PairBound ν n r s (bound A q r s η)

theorem detection {q : ℝ} (hν : IsFreeBoundaryState betaChi ν) (h : PairDetection ν q) :
    Report.Detection ν q (.axial 0) (polynomial ν) := by
  intro n η hη
  have hp := price_pos n
  obtain ⟨k,U,hh⟩ := h n _ (div_pos hη hp)
  refine ⟨max k 3, max U 0, ?_⟩
  filter_upwards [hh] with r hr s hs A hA he Y hY ht
  have hA' := (le_max_right U 0).trans hA
  have hu := hr s ((Nat.mul_le_mul_right _ (le_max_left _ _)).trans hs) A
    ((le_max_left _ _).trans hA) he
  refine (polynomial_le hν hY ht ((Nat.mul_le_mul_right _ (le_max_right _ _)).trans hs)
    (by unfold bound; positivity) hu).trans_eq ?_
  unfold bound
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
