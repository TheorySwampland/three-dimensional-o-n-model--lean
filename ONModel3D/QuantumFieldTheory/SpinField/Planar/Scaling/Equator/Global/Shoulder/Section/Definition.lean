module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Tent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Boxes for the central pair and the two strings of affine sections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Section

open Set Tent
open scoped Topology
open scoped Classical

variable {f p : ℝ → ℝ} {x u d L M K σ : ℝ} {i j : ℕ}

def factor (K M : ℝ) := 100*(1+K+M)

def ratio (K M : ℝ) := 1 / (128*factor K M)

def center (x d : ℝ) (j : ℕ) (σ : ℝ) :=
  if j = 0 then x else x + σ*(node d j + scale d j/4)

def width (d : ℝ) (j : ℕ) :=
  if j = 0 then 5*scale d j/8 else 3*scale d j/8

/-- Before reading the next section, only the inner shoulder has
already been filled up to the upper graph. -/
def base (f : ℝ → ℝ) (L d M x : ℝ) (j : ℕ) (v : ℝ) :=
  if |v-x| < node d j then graph f L d M x v else graph f L d (-M) x v

theorem measurable_base (f : ℝ → ℝ) (L d M x : ℝ) (j : ℕ) :
    Measurable (base f L d M x j) :=
  Measurable.ite ((isOpen_lt (continuous_id'.sub continuous_const).abs continuous_const).measurableSet)
    (measurable_graph _ _ _ _ _) (measurable_graph _ _ _ _ _)

theorem factor_ge (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) : 1 ≤ factor K M := by
  unfold factor
  linarith

theorem ratio_mem (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) : ratio K M ∈ Ioc (0:ℝ) (1/32) := by
  have ht := factor_ge hK hM
  have hf : 0 < factor K M := zero_lt_one.trans_le ht
  exact ⟨by unfold ratio; positivity, (div_le_div_of_nonneg_left zero_le_one
    (by norm_num : (0:ℝ) < 32) (by linarith only [ht]))⟩

theorem margin (hK : 0 ≤ K) (hM : 16*(1+K) ≤ M) (t : ℝ) :
    ratio K M * (factor K M * t) = t/128 := by
  have hf := zero_lt_one.trans_le (factor_ge hK hM)
  rw [ratio,← mul_assoc,← div_div,div_mul_cancel₀ _ hf.ne',one_div,inv_mul_eq_div]

theorem width_bound (hd : 0 < d) (j : ℕ) :
    3*scale d j/8 ≤ width d j ∧ width d j ≤ 5*scale d j/8 := by
  have ht := scale_pos hd j
  unfold width
  split <;> constructor <;> linarith

theorem center_bound (hd : 0 < d) (hσ : σ = 1 ∨ σ = -1) (j : ℕ) :
    |center x d j σ-x| ≤ d - 3*scale d j/4 := by
  have ht := scale_le hd j
  unfold center
  split
  · rw [sub_self,abs_zero]; linarith
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (show 0 ≤ node d j + scale d j/4 from
    add_nonneg (node_nonneg hd j) (div_nonneg (scale_pos hd j).le (by norm_num)))]
  rcases hσ with rfl|rfl <;> simp only [abs_neg,abs_one,node] <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Section
end
