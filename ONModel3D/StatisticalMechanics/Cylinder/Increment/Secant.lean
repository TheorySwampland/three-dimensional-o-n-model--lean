module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Total
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width

/-! Comparison of an arbitrary later displacement with the second-difference test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

open Stationary
open FixedCenter.Large.Charge (integrable_of_continuous)

theorem diff_secant {r : ℕ → ℝ} (hc : ∀ n, 2*r (n+1) ≤ r n + r (n+2))
    (hm : 0 < m) (hj : m ≤ j) :
    form r (diff j) / j ≤ form r (diff m) / m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hj' : 0 < (j : ℝ) := Nat.cast_pos.mpr (hm.trans_le hj)
  have h := Angular.secant hc hm hj
  field_simp at h
  rw [form_diff,form_diff,div_le_div_iff₀ hj' hm']
  linarith only [h]

theorem secant_test {r : ℕ → ℝ} (hc : ∀ n, 2*r (n+1) ≤ r n + r (n+2))
    (hm : 0 < m) (hj : m ≤ j) :
    form r (diff j) / j ≤ form r (test m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h := diff_secant hc hm (by omega : m ≤ 2*m)
  rw [Nat.cast_mul,Nat.cast_ofNat] at h
  refine (diff_secant hc hm hj).trans ?_
  rw [form_test]
  field_simp at h ⊢
  linarith only [h]

theorem displacement_le (N L : ℕ+) (hβ : 0 ≤ β) (hm : 0 < m) (hj : m ≤ j) :
    (L.val : ℝ)^2 / j * gap N L β j ≤ total N L β (test m) := by
  have h := secant_test (traced_convex hβ (mean N L)) hm hj
  rw [traced_diff β (hm.trans_le hj)] at h
  rw [total_eq,div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

theorem width_large (m : ℕ) : ∀ᶠ L in widths, m ≤ L.val := by
  filter_upwards [(eventually_ge_atTop (⟨m+1,by omega⟩ : ℕ+)).filter_mono Shape.widths_le]
    with L hL
  exact le_trans (Nat.le_succ m) hL

theorem step_large (m : ℕ) : ∀ᶠ L in widths, m ≤ step L := by
  filter_upwards [width_large (m*m)] with L hL
  exact Nat.le_sqrt.mpr hL

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
