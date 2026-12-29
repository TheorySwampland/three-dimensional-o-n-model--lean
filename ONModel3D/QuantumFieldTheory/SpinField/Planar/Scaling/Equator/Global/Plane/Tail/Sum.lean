module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Tail.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The uniform geometric cost of all digits past the first k in a finite set of sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy
open Weight (price factor)

def quota (β : ℝ) (A : Finset Sweep.Site) (k : ℕ) : ℝ :=
  A.card * (2*factor β) * (1/2:ℝ)^k

variable {A : Finset Sweep.Site} {k m : ℕ} {β : ℝ} {F : Finset Bit → ℝ}

theorem quota_nonneg (β : ℝ) (A : Finset Sweep.Site) (k : ℕ) :
    0 ≤ quota β A k := by unfold quota factor; positivity

theorem small (β : ℝ) (A : Finset Sweep.Site) :
    Tendsto (quota β A) atTop (𝓝 0) := by
  unfold quota
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
      (by norm_num)).const_mul ((A.card:ℝ) * (2*factor β))

theorem total (β : ℝ) (A : Finset Sweep.Site) (k : ℕ) :
    ∑ i ∈ block k A, 4 * price β i.2 = quota β A 0 - quota β A k := by
  have h : ∑ j ∈ Finset.range k, 4 * price β j = 2*factor β*(1 - (1/2:ℝ)^k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,ih,price,Angle.step,← one_div_pow,pow_succ]
      ring
  rw [block,Finset.sum_product]
  simp only [h,Finset.sum_const,nsmul_eq_mul,quota,pow_zero]
  ring

theorem remainder (β : ℝ) (A : Finset Sweep.Site) (hk : k ≤ m) :
    ∑ i ∈ block m A \ block k A, 4 * price β i.2 ≤ quota β A k := by
  rw [Finset.sum_sdiff_eq_sub (block_mono hk (Finset.Subset.refl A)),total,total]
  linarith only [quota_nonneg β A m]

theorem sum_le (hs : Submodular F) (he : F ∅ = 0)
    (h : ∀ i : Bit, F {i} ≤ 4 * price β i.2) (T : Finset Bit) :
    F T ≤ ∑ i ∈ T, 4 * price β i.2 := by
  induction T using Finset.induction_on with
  | empty => simp [he]
  | @insert i T hi ih =>
    have hg := hs.increment_antitone (Finset.empty_subset T) hi
    rw [increment,increment,he,sub_zero] at hg
    rw [Finset.sum_insert hi]
    exact sub_le_iff_le_add.mp (hg.trans (h i)) |>.trans (add_le_add le_rfl ih)

theorem price_le (hs : Submodular F) (he : F ∅ = 0)
    (h : ∀ i : Bit, F {i} ≤ 4 * price β i.2) (A : Finset Sweep.Site) (hk : k ≤ m) :
    F (block m A \ block k A) ≤ quota β A k :=
  (sum_le hs he h _).trans (remainder β A hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Tail
end
