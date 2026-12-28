module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Scale

/-! # Bounds and locality of the normalized spatial sum -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
variable {F : Reading} {k : ℕ} {t L : ℝ}

abbrev Law := ProbabilityMeasure (SpinConfiguration 2)

theorem integrable (μ : Law) {f : SpinConfiguration 2 → ℝ} (hf : Continuous f) :
    Integrable f μ.toMeasure :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

def total (F : Reading) (n : ℕ) (o : Site) (σ : SpinConfiguration 2) :=
  ∑ x ∈ move o (box n), F n o x σ

def normalized (s : ℕ → ℝ) (r : ℕ) (F : Reading) (n : ℕ) (o : Site)
    (σ : SpinConfiguration 2) := weight s r n * total F n o σ

theorem normalized_eq (s : ℕ → ℝ) (r : ℕ) (F : Reading) (n : ℕ) (o : Site)
    (σ : SpinConfiguration 2) :
    normalized s r F n o σ = s r / s n * average F n o σ := by
  rw [normalized,total,weight,average,cardinal,size]
  simp only [div_eq_mul_inv,mul_inv]
  ring

namespace Control

variable (h : Control s C r F)

include h

theorem local_total (hn : 2*r ≤ n) (o : Site) :
    DependsOn (total F n o) (move o (box (2*n+1)) : Set Site) :=
  fun _ _ he => Finset.sum_congr rfl fun _ hx => h.locality hn hx he

theorem continuous_total (hn : 2*r ≤ n) (o : Site) : Continuous (total F n o) :=
  continuous_finsetSum _ fun _ hx => h.continuous hn hx

theorem continuous_normalized (hn : 2*r ≤ n) (o : Site) :
    Continuous (normalized s r F n o) :=
  continuous_const.mul (h.continuous_total hn o)

theorem nonneg_total (hn : 2*r ≤ n) (o : Site) (σ : SpinConfiguration 2) :
    0 ≤ total F n o σ :=
  Finset.sum_nonneg fun _ hx => h.nonneg hn hx σ

theorem nonneg_normalized (hs : Scale s β C) (hr : 1 ≤ r) (hn : 2*r ≤ n)
    (o : Site) (σ : SpinConfiguration 2) : 0 ≤ normalized s r F n o σ :=
  mul_nonneg (weight_pos hs hr (by omega : 1 ≤ n)).le (h.nonneg_total hn o σ)

theorem upper_average (hn : 2*r ≤ n) (o : Site) (σ : SpinConfiguration 2) :
    average F n o σ ≤ 2 := by
  have hv : 0 < ((move o (box n)).card : ℝ) := by rw [cardinal]; exact size_pos _
  rw [average,div_le_iff₀ hv]
  refine (Finset.sum_le_sum (s := move o (box n)) fun _ hx => h.upper hn hx σ).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem small (hs : Scale s β C) (hr : 1 ≤ r) (hn : 2*r ≤ n)
    (hk : n < 2*k*r) (o : Site) (σ : SpinConfiguration 2) :
    normalized s r F n o σ ≤ 2 * C * (2*(k:ℝ))^β := by
  have ha := hs.positive _ hr
  have hb := hs.positive n (by omega)
  have hc : 0 < C := zero_lt_one.trans_le hs.constant
  have hl : (n:ℝ)/r ≤ 2*k := (div_le_iff₀ (by positivity : 0 < (r:ℝ))).mpr
    (by exact_mod_cast hk.le)
  rw [normalized_eq]
  refine (mul_le_mul_of_nonneg_left (h.upper_average hn o σ) (div_pos ha hb).le).trans ?_
  rw [mul_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hs.ratio r n hr (by omega)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hl hs.pos.le) hc.le))
    (by norm_num)

theorem mean (hs : Scale s β C) (hr : 1 ≤ r) (hn : 2*r ≤ n) (o : Site) :
    (∫ σ, normalized s r F n o σ ∂(reference n o).toMeasure) ≤ C := by
  have ha := hs.positive _ hr
  have hb := hs.positive n (by omega)
  have hc := size_pos n
  unfold normalized total
  rw [integral_const_mul,integral_finsetSum _ (fun _ hx => integrable _ (h.continuous hn hx))]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun _ hx => h.first hn hx)) (weight_pos hs hr (by omega : 1 ≤ n)).le).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,cardinal,weight]
  change _ * (size n * _) = _
  field_simp

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end
