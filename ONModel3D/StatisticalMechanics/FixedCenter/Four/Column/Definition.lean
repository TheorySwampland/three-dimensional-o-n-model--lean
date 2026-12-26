module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Record.Tower

/-! Single-column quantities of `center/pair.md`, with a common notation
for the original mean and the mean conditional on the outer record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column

open LeeYang Moderate Moderate.Compare
open LayerBridge.Capacity (mean_const_mul)

variable {I : Type} {N : ℕ+}

def mag (L : ((I → Spin N) → ℝ) → ℝ) (a : Fin N) (i : I) :=
  L (fun σ => (σ i).val a)

def pair (L : ((I → Spin N) → ℝ) → ℝ) (b : Fin N) (i j : I) :=
  L (fun σ => (σ i).val b * (σ j).val b)

def same (L : ((I → Spin N) → ℝ) → ℝ) (a b : Fin N) (i j : I) :=
  L (fun σ => (σ i).val a * (σ j).val a - (σ i).val b * (σ j).val b)

variable [Fintype I] {H : (I → Spin N) → ℝ}

def spread (L : ((I → Spin N) → ℝ) → ℝ) (b : Fin N) (c : I → ℝ) :=
  L (fun σ => (projection c b σ)^2)

theorem mean_projection (hH : Continuous H) (a : Fin N) (c : I → ℝ) :
    mean H (projection c a) = ∑ i, c i * mag (mean H) a i := by
  have h := mean_sum hH Finset.univ (F := fun i σ => c i * (σ i).val a)
    (fun i _ => continuous_const.mul (continuous_coord i a))
  simp only [mean_const_mul] at h
  exact h

theorem mean_spread (hH : Continuous H) (b : Fin N) (c : I → ℝ) :
    spread (mean H) b c = ∑ i, ∑ j, c i * c j * pair (mean H) b i j := by
  let f (i j : I) (σ : I → Spin N) := c i * c j * ((σ i).val b * (σ j).val b)
  have hc (i j) : Continuous (f i j) :=
    continuous_const.mul ((continuous_coord i b).mul (continuous_coord j b))
  have he (σ : I → Spin N) : (projection c b σ)^2 = ∑ i, ∑ j, f i j σ := by
    rw [sq, projection, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  simp only [spread, he]
  rw [mean_sum hH Finset.univ (F := fun i σ => ∑ j, f i j σ)
    (fun i _ => continuous_finsetSum _ (fun j _ => hc i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mean_sum hH Finset.univ (F := f i) (fun j _ => hc i j)]
  exact Finset.sum_congr rfl fun j _ => mean_const_mul _ _ _

theorem spread_nonneg (H : (I → Spin N) → ℝ) (b : Fin N) (c : I → ℝ) :
    0 ≤ spread (mean H) b c := Record.mean_nonneg fun _ => sq_nonneg _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Column
end
