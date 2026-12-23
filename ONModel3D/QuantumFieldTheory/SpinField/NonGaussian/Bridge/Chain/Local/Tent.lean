module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Sum

/-! A partition of a window into cells of side 2⁻ʲ by products of hat functions. Two cells which are not close neighbours have windows at a positive distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open scoped Topology
variable {r : ℝ} {φ χ : Point 2 → ℝ} {j L : ℕ} {z z' : Site} {X : Point 2}

def hat (u : ℝ) : ℝ := max 0 (1-|u|)

theorem hat_nonneg (u : ℝ) : 0 ≤ hat u := le_max_left ..

theorem hat_le (u : ℝ) : hat u ≤ 1 := max_le zero_le_one (by linarith only [abs_nonneg u])

theorem hat_support {u : ℝ} (h : hat u ≠ 0) : |u| < 1 := by
  by_contra hn
  exact h (max_eq_left (by linarith only [not_lt.mp hn]))

theorem hat_continuous : Continuous hat := continuous_const.max (continuous_const.sub continuous_abs)

theorem hat_sum {N : ℕ} {u : ℝ} (h : |u| ≤ N) : ∑ m ∈ Finset.Icc (-(N:ℤ)) N, hat (u-m) = 1 := by
  let n := ⌊u⌋
  have h₁ : (n:ℝ) ≤ u := Int.floor_le u
  have h₂ : u < n+1 := Int.lt_floor_add_one u
  have h₃ (m : ℤ) (hm : hat (u-m) ≠ 0) : m = n ∨ m = n+1 := by
    obtain ⟨a₁,a₂⟩ := abs_lt.mp (hat_support hm)
    have b₁ : m < n+2 := by
      have : (m:ℝ) < (n+2:ℤ) := by push_cast; linarith only [a₁,h₂]
      exact_mod_cast this
    have b₂ : n-1 < m := by
      have : ((n-1:ℤ):ℝ) < m := by push_cast; linarith only [a₂,h₁]
      exact_mod_cast this
    omega
  have h₄ (m : ℤ) (hm : hat (u-m) ≠ 0) : m ∈ Finset.Icc (-(N:ℤ)) N := by
    obtain ⟨a₁,a₂⟩ := abs_lt.mp (hat_support hm)
    obtain ⟨b₁,b₂⟩ := abs_le.mp h
    have c₁ : (-(N:ℤ):ℤ)-1 < m := by
      have : ((-(N:ℤ)-1:ℤ):ℝ) < m := by push_cast; linarith only [a₂,b₁]
      exact_mod_cast this
    have c₂ : m < (N:ℤ)+1 := by
      have : (m:ℝ) < ((N:ℤ)+1:ℤ) := by push_cast; linarith only [a₁,b₂]
      exact_mod_cast this
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have h₅ : ∑ m ∈ ({n,n+1} : Finset ℤ), hat (u-m) = 1 := by
    rw [Finset.sum_pair (by omega),hat,hat]
    push_cast
    rw [abs_of_nonneg (by linarith only [h₁]),abs_of_nonpos (by linarith only [h₂]),max_eq_right (by linarith only [h₂]),
      max_eq_right (by linarith only [h₁])]
    ring
  rw [← h₅,Finset.sum_subset (Finset.subset_union_left (s₂ := ({n,n+1} : Finset ℤ))) fun m _ hm => by_contra fun k => hm (h₄ m k)]
  refine (Finset.sum_subset Finset.subset_union_right fun m _ hm => by_contra fun k => hm ?_).symm
  rcases h₃ m k with e | e <;> simp [e]

/-- The hat function of the cell z of side 2⁻ʲ. -/
def tent (j : ℕ) (z : Site) (X : Point 2) : ℝ := ∏ k, hat (2^j*X k-z k)

theorem tent_nonneg : 0 ≤ tent j z X := Finset.prod_nonneg fun _ _ => hat_nonneg _

theorem tent_le : tent j z X ≤ 1 := Finset.prod_le_one₀ (fun _ _ => hat_nonneg _) fun _ _ => hat_le _

theorem tent_support (h : tent j z X ≠ 0) (k : Fin 3) : |(2:ℝ)^j*X k-z k| < 1 :=
  hat_support (Finset.prod_ne_zero_iff.mp h k (Finset.mem_univ k))

theorem tent_continuous : Continuous (tent j z) := continuous_finsetProd _ fun k _ =>
  hat_continuous.comp ((continuous_const.mul (continuous_apply k)).sub continuous_const)

theorem tent_sum (h : ‖X‖ ≤ L) : ∑ z ∈ box (L*2^j), tent j z X = 1 := by
  have hb : box (L*2^j) = Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-((L*2^j:ℕ):ℤ)) (L*2^j:ℕ) := by
    ext z
    rw [Critical.mem_box_norm,Fintype.mem_piFinset,pi_norm_le_iff_of_nonneg (by positivity)]
    refine forall_congr' fun k => ?_
    rw [Int.norm_eq_abs,Finset.mem_Icc,← abs_le]
    exact_mod_cast Iff.rfl
  rw [hb]
  refine (Finset.prod_univ_sum (fun _ : Fin 3 => Finset.Icc (-((L*2^j:ℕ):ℤ)) (L*2^j:ℕ)) fun k (m : ℤ) => hat (2^j*X k-m)).symm.trans ?_
  refine Finset.prod_eq_one fun k _ => hat_sum ?_
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j),mul_comm]
  push_cast
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm X k).trans h) (by positivity)

/-- The part of a window in one cell. -/
def cut (j : ℕ) (φ : Point 2 → ℝ) (z : Site) (X : Point 2) : ℝ := φ X*tent j z X

theorem cut_spread (h : Spread r φ) (j : ℕ) (z : Site) : Spread r (cut j φ z) :=
  ⟨h.continuous.mul tent_continuous,fun X => mul_nonneg (h.nonneg X) tent_nonneg,fun X hX => h.inside X (left_ne_zero_of_mul hX)⟩

theorem cut_le (h : 0 ≤ φ) : cut j φ z ≤ φ := fun X => mul_le_of_le_one_right (h X) tent_le

theorem cut_sum (h : Spread r φ) (hr : r ≤ L) (j : ℕ) (X : Point 2) : ∑ z ∈ box (L*2^j), cut j φ z X = φ X := by
  by_cases hX : φ X = 0
  · simp [cut,hX]
  · simp only [cut]
    rw [← Finset.mul_sum,tent_sum ((h.inside X hX).trans hr),mul_one]

/-- Cells whose indices differ by at most three. -/
def Close (z z' : Site) : Prop := ∀ k, |z k-z' k| ≤ 3

instance : DecidableRel Close := fun z z' => inferInstanceAs (Decidable (∀ k, |z k-z' k| ≤ 3))

theorem Close.symm (h : Close z z') : Close z' z := fun k => by rw [abs_sub_comm]; exact h k

theorem apart_dist (h : ¬Close z z') {X Y : Point 2} (hX : tent j z X ≠ 0) (hY : tent j z' Y ≠ 0) : 1/2^j ≤ dist X Y := by
  unfold Close at h
  push Not at h
  obtain ⟨k,hk⟩ := h
  have h₁ := tent_support hX k
  have h₂ := tent_support hY k
  have h₃ : (4:ℝ) ≤ |(z k:ℝ)-z' k| := by exact_mod_cast hk
  have h₄ : |(z k:ℝ)-z' k| ≤ |(2:ℝ)^j*X k-z k|+(|(2:ℝ)^j*Y k-z' k|+2^j*|X k-Y k|) := by
    have e : (z k:ℝ)-z' k = -((2:ℝ)^j*X k-z k)+(((2:ℝ)^j*Y k-z' k)+2^j*(X k-Y k)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (abs_neg _).le ((abs_add_le _ _).trans (add_le_add_right ?_ _)))
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j)]
  have h₅ : |X k-Y k| ≤ dist X Y := by
    rw [dist_eq_norm]
    exact norm_le_pi_norm (X-Y) k
  rw [div_le_iff₀ (by positivity)]
  have h₆ := mul_le_mul_of_nonneg_left h₅ (by positivity : (0:ℝ) ≤ 2^j)
  linarith only [h₁,h₂,h₃,h₄,h₆]

theorem cut_far (h : ¬Close z z') : Far (1/2^j) (cut j φ z) (cut j χ z') := fun _ _ hX hY =>
  apart_dist h (right_ne_zero_of_mul hX) (right_ne_zero_of_mul hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
