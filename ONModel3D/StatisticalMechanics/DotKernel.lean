module

public import ONModel3D.StatisticalMechanics.Cylinder
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Strict positivity of the exponential dot-product kernel on a compact
space with finitely many separating real coordinates. We apply a continuous
functional in both variables, so no signed-measure representation is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace DotKernel

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype I]

def rankOne (p : C(X,ℝ)) : C(X,C(X,ℝ)) :=
  ⟨fun x => p x • p, p.continuous.smul continuous_const⟩

def gram (a : I → C(X,ℝ)) : C(X,C(X,ℝ)) := ∑ i, rankOne (a i)

theorem gram_apply (a : I → C(X,ℝ)) (x y : X) :
    gram a x y = ∑ i, a i x * a i y := by
  simp [gram, rankOne, ContinuousMap.sum_apply]

def both (L : C(X,ℝ) →L[ℝ] ℝ) : C(X,C(X,ℝ)) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.compLeftContinuous ℝ X L)

theorem both_apply (L : C(X,ℝ) →L[ℝ] ℝ) (K : C(X,C(X,ℝ))) :
    both L K = L ⟨fun x => L (K x), L.continuous.comp K.continuous⟩ := rfl

def weighted (L : C(X,ℝ) →L[ℝ] ℝ) (p : C(X,ℝ)) : C(X,ℝ) →L[ℝ] ℝ :=
  L.comp (ContinuousLinearMap.mul ℝ C(X,ℝ) p)

theorem weighted_apply (L : C(X,ℝ) →L[ℝ] ℝ) (p f : C(X,ℝ)) : weighted L p f = L (p * f) := rfl

theorem both_rankOne_mul (L : C(X,ℝ) →L[ℝ] ℝ) (p : C(X,ℝ)) (K : C(X,C(X,ℝ))) :
    both L (rankOne p * K) = both (weighted L p) K := by
  rw [both_apply, both_apply, weighted_apply]
  apply congrArg L
  ext x
  change L ((p x • p) * K x) = p x * L (p * K x)
  rw [smul_mul_assoc, map_smul, smul_eq_mul]

theorem both_one (L : C(X,ℝ) →L[ℝ] ℝ) : both L 1 = (L 1)^2 := by
  rw [both_apply]
  have hc : (⟨fun _ => L 1, continuous_const⟩ : C(X,ℝ)) = L 1 • (1 : C(X,ℝ)) := by
    ext x
    simp
  change L (⟨fun _ => L 1, continuous_const⟩ : C(X,ℝ)) = _
  rw [hc, map_smul, smul_eq_mul, sq]

theorem both_pow_succ (a : I → C(X,ℝ)) (L : C(X,ℝ) →L[ℝ] ℝ) (n : ℕ) :
    both L (gram a ^ (n+1)) = ∑ i, both (weighted L (a i)) (gram a ^ n) := by
  rw [pow_succ' (gram a) n]
  have h : gram a * gram a ^ n = ∑ i, rankOne (a i) * gram a ^ n :=
    Finset.sum_mul Finset.univ (fun i => rankOne (a i)) (gram a ^ n)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ => both_rankOne_mul _ _ _

theorem both_pow_nonneg (a : I → C(X,ℝ)) (L : C(X,ℝ) →L[ℝ] ℝ) (n : ℕ) :
    0 ≤ both L (gram a ^ n) := by
  induction n generalizing L with
  | zero => rw [pow_zero (gram a), both_one]; exact sq_nonneg _
  | succ n ih =>
    rw [both_pow_succ]
    exact Finset.sum_nonneg fun _ _ => ih _

def AnnihilatesPowers (a : I → C(X,ℝ)) (L : C(X,ℝ) →L[ℝ] ℝ) : Prop :=
  ∀ n : ℕ, both L (gram a ^ n) = 0

variable {a : I → C(X,ℝ)} {L : C(X,ℝ) →L[ℝ] ℝ}

theorem AnnihilatesPowers.one (h : AnnihilatesPowers a L) : L 1 = 0 := by
  have h0 := h 0
  rw [pow_zero (gram a), both_one] at h0
  exact sq_eq_zero_iff.mp h0

theorem AnnihilatesPowers.coord (h : AnnihilatesPowers a L) (i : I) :
    AnnihilatesPowers a (weighted L (a i)) := by
  intro n
  have hs := h (n+1)
  rw [both_pow_succ] at hs
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    both_pow_nonneg a (weighted L (a j)) n)).mp hs i (Finset.mem_univ _)

/-- Induct on the coordinate algebra with an arbitrary right factor.
This retains the annihilation property under multiplication. -/
theorem AnnihilatesPowers.polynomial (h : AnnihilatesPowers a L)
    {f : C(X,ℝ)} (hf : f ∈ Algebra.adjoin ℝ (Set.range a)) : L f = 0 := by
  let Z := fun g : C(X,ℝ) => ∀ D : C(X,ℝ) →L[ℝ] ℝ, AnnihilatesPowers a D → D g = 0
  have hm : ∀ g, Z g → Z (f * g) := by
    refine Algebra.adjoin_induction (p := fun p _ => ∀ g, Z g → Z (p * g)) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i,rfl⟩ g hg D hD
      exact hg _ (hD.coord i)
    · intro r g hg D hD
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, hg _ hD, smul_zero]
    · intro p q _ _ hp hq g hg D hD
      rw [add_mul, map_add, hp g hg D hD, hq g hg D hD, zero_add]
    · intro p q _ _ hp hq g hg
      rw [mul_assoc]
      exact hp _ (hq _ hg)
  simpa only [mul_one] using hm 1 (fun _ hD => hD.one) L h

theorem AnnihilatesPowers.eq_zero (h : AnnihilatesPowers a L)
    (hs : ∀ x y : X, x ≠ y → ∃ i, a i x ≠ a i y) : L = 0 := by
  let A := Algebra.adjoin ℝ (Set.range a)
  have ha : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := hs x y hxy
    exact ⟨a i,⟨a i,Algebra.subset_adjoin (Set.mem_range_self i),rfl⟩,hi⟩
  have hz : closure (A : Set C(X,ℝ)) ⊆ {f | L f = 0} :=
    closure_minimal (fun _ hf => h.polynomial hf) (isClosed_eq L.continuous continuous_const)
  apply ContinuousLinearMap.ext
  intro f
  exact hz (ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints A ha f)

def exponential (β : ℝ) (a : I → C(X,ℝ)) : C(X,C(X,ℝ)) :=
  ContinuousMap.curry ⟨fun p => Real.exp (β * ∑ i, a i p.1 * a i p.2),
    (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      ((a i).continuous.comp continuous_fst).mul ((a i).continuous.comp continuous_snd))).rexp⟩

omit [CompactSpace X] in
theorem exponential_apply (β : ℝ) (a : I → C(X,ℝ)) (x y : X) :
    exponential β a x y = Real.exp (β * ∑ i, a i x * a i y) := rfl

theorem exponential_series (β : ℝ) (a : I → C(X,ℝ)) :
    HasSum (fun n : ℕ => ((n.factorial : ℝ)⁻¹ * β^n) • gram a ^ n) (exponential β a) := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (β • gram a)
  simp only [smul_pow, smul_smul] at hs
  convert hs using 1
  symm
  ext x y
  have he := (ContinuousMap.evalCLM ℝ y).hasSum ((ContinuousMap.evalCLM ℝ x).hasSum hs)
  have hr := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (β * ∑ i, a i x * a i y)
  rw [exponential_apply, Real.exp_eq_exp_ℝ]
  apply HasSum.unique he
  simpa only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
    ContinuousMap.pow_apply,gram_apply,smul_eq_mul,mul_pow,mul_assoc] using hr

theorem annihilatesPowers_of_exp {β : ℝ} (hβ : 0 < β) (h : both L (exponential β a) = 0) :
    AnnihilatesPowers a L := by
  have hs := (both L).hasSum (exponential_series β a)
  simp only [h, map_smul, smul_eq_mul] at hs
  intro n
  have hpos (j : ℕ) : 0 < (j.factorial : ℝ)⁻¹ * β^j :=
    mul_pos (inv_pos.mpr (by exact_mod_cast Nat.factorial_pos j)) (pow_pos hβ j)
  have hn := le_hasSum hs n
    (fun j _ => mul_nonneg (hpos j).le (both_pow_nonneg a L j))
  exact le_antisymm (nonpos_of_mul_nonpos_right hn (hpos n)) (both_pow_nonneg a L n)

theorem eq_zero_of_exp {β : ℝ} (hβ : 0 < β)
    (hs : ∀ x y : X, x ≠ y → ∃ i, a i x ≠ a i y)
    (h : ∀ x, L (exponential β a x) = 0) : L = 0 := by
  apply AnnihilatesPowers.eq_zero _ hs
  apply annihilatesPowers_of_exp hβ
  rw [both_apply]
  convert L.map_zero using 2
  ext x
  exact h x

end DotKernel

end QFTModel.ONModel3D.StatisticalMechanics
end
