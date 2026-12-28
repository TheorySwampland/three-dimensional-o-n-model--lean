module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Product

/-! Linearizing a weighted time before integration. Repeated marks,
nearby marks and marks near the terminal are charged to a single
local clock. Only separated tuples pay the high moment price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume

open NonGaussian
open Relative.Weak (Spaced)
open Dipole.Label (Far)
open Long.Cone.Calm (not_spaced)
open scoped Classical

variable {α : Type} [Fintype α] {m l D : ℕ} {a : α → ℝ} {H ε : ℝ}

def spread (m : ℕ) (loc : α → Site) (t : Site) (D l : ℕ) : Finset (Fin m → α) :=
  Finset.univ.filter fun w => Spaced (List.ofFn fun i => loc (w i)) t (D*l) l

def visits (a : α → ℝ) (loc : α → Site) (R : ℕ) (x : Site) :=
  ∑ y, a y * (if ¬ Far R x (loc y) then (1:ℝ) else 0)

theorem rest (loc : α → Site) (t : Site) (ha : 0 ≤ a) (hD : 1 ≤ D) (hl : 1 ≤ l)
    (hv : ∀ (R : ℕ), R ≤ D*l+2*l → ∀ x, visits a loc R x ≤ H) (m : ℕ) :
    (∑ w ∈ Finset.univ \ spread (m+2) loc t D l, product a w) ≤
      ((m:ℝ)+2)^2 * H * (∑ x, a x)^(m+1) := by
  let f (x : α) : ℝ := if ¬ Far (2*l) t (loc x) then 1 else 0
  let g (x y : α) : ℝ := if ¬ Far (D*l+2*l) (loc x) (loc y) then 1 else 0
  have hf (x : α) : 0 ≤ f x := by unfold f; split <;> norm_num
  have hg (x y : α) : 0 ≤ g x y := by unfold g; split <;> norm_num
  let A (w : Fin (m+2) → α) := ∑ i, f (w i)
  let B (w : Fin (m+2) → α) := ∑ i, ∑ j ∈ Finset.univ.erase i, g (w i) (w j)
  have hA (w) : 0 ≤ A w := Finset.sum_nonneg fun _ _ => hf _
  have hB (w) : 0 ≤ B w := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hg _ _
  have hyes (w) (hw : w ∈ Finset.univ \ spread (m+2) loc t D l) : 1 ≤ A w + B w := by
    have hs : ¬ Spaced (List.ofFn fun i => loc (w i)) t (D*l) l := by
      exact fun h => (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rcases not_spaced hl (Nat.le_mul_of_pos_left _ hD) hs with ⟨i,j,hij,h⟩|⟨i,h⟩
    · refine le_add_of_nonneg_of_le (hA _) ?_
      have he := Finset.single_le_sum (s := Finset.univ)
        (f := fun i => ∑ j ∈ Finset.univ.erase i, g (w i) (w j))
        (fun _ _ => Finset.sum_nonneg fun _ _ => hg _ _) (Finset.mem_univ i)
      refine le_trans ?_ he
      exact (show (1:ℝ) = g (w i) (w j) from (ite_eq_left h).symm).trans_le
        (Finset.single_le_sum (f := fun j => g (w i) (w j)) (fun _ _ => hg _ _)
          (Finset.mem_erase.mpr ⟨hij.ne',Finset.mem_univ j⟩))
    exact le_add_of_le_of_nonneg ((show (1:ℝ) = f (w i) from (ite_eq_left h).symm).trans_le
      (Finset.single_le_sum (f := fun i => f (w i)) (fun _ _ => hf _) (Finset.mem_univ i))) (hB _)
  refine le_trans (Finset.sum_le_sum fun w hw =>
    le_mul_of_one_le_right (product_nonneg ha w) (hyes w hw)) ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun w _ _ => mul_nonneg (product_nonneg ha w) (add_nonneg (hA w) (hB w)))).trans ?_
  simp only [A,B,mul_add,Finset.sum_add_distrib]
  rw [single_sum a f (m+1),double_sum a g m]
  have hp := Finset.sum_nonneg (s := Finset.univ) (fun x _ => ha x)
  have he : ∑ x, a x * ∑ y, a y * g x y ≤ (∑ x, a x) * H := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hv _ le_rfl (loc x)) (ha x)
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (show ∑ x, a x * f x ≤ H from hv _ (by omega) t) (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq (by push_cast; ring)

theorem linear (loc : α → Site) (t : Site) (ha : 0 ≤ a) (hD : 1 ≤ D) (hl : 1 ≤ l)
    (hv : ∀ (R : ℕ), R ≤ D*l+2*l → ∀ x, visits a loc R x ≤ H) (hH : 0 ≤ H)
    (hε : 0 < ε) (m : ℕ) :
    ∑ x, a x ≤ ε + ((m:ℝ)+2)^2 * H +
      (ε^(m+1))⁻¹ * ∑ w ∈ spread (m+2) loc t D l, product a w := by
  have hp := Finset.sum_nonneg (s := spread (m+2) loc t D l)
    (fun w _ => product_nonneg ha w)
  rcases le_or_gt (∑ x, a x) ε with he|he
  · exact he.trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl
      (by positivity)) (by positivity))
  have h₀ := hε.trans he
  have h₁ := Finset.sum_sdiff (f := product a) (Finset.subset_univ (spread (m+2) loc t D l))
  rw [product_sum,pow_succ] at h₁
  have h₂ := rest loc t ha hD hl hv m
  have h₃ : ∑ x, a x ≤ ((m:ℝ)+2)^2 * H +
      ((∑ x, a x)^(m+1))⁻¹ * ∑ w ∈ spread (m+2) loc t D l, product a w := by
    apply le_of_mul_le_mul_right _ (pow_pos h₀ (m+1))
    rw [add_mul,mul_right_comm _ (∑ w ∈ spread (m+2) loc t D l, product a w),
      inv_mul_cancel₀ (pow_pos h₀ (m+1)).ne',one_mul]
    linarith only [h₁,h₂]
  exact h₃.trans (add_le_add (le_add_of_nonneg_left hε.le)
    (mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hε _)
      (pow_le_pow_left₀ hε.le he.le _)) hp))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume
end
