module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Deletion

/-! # Transferring the spatial sum through the parent update -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
variable {F : Reading} {k : ℕ} {t L : ℝ}

theorem cover_sum (hm : 1 ≤ m) {f : Site → ℝ} (hf : ∀ x ∈ move o (box n), 0 ≤ f x) :
    (∑ x ∈ move o (box n), f x) ≤
      ∑ i : Index n m, ∑ x ∈ move o (box n) ∩ move (center o i) (box m), f x := by
  simp only [← Finset.filter_mem_eq_inter,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x hx => ?_
  obtain ⟨i,hi⟩ := cover hm hx
  have hh := Finset.single_le_sum (f := fun j : Index n m =>
    if x ∈ move (center o j) (box m) then f x else 0)
      (fun _ _ => by split; exact hf x hx; exact le_rfl) (Finset.mem_univ i)
  rw [ite_eq_left hi] at hh
  exact hh

def batch (s : ℕ → ℝ) (r : ℕ) (F : Reading) (n m : ℕ) (o : Site) (t : ℝ)
    (c : Color) (τ : SpinConfiguration 2) : ℝ :=
  ∑ i : Group n m c, t * normalized s r F m (center o i.val) τ

namespace Control

variable (h : Control s C r F)

include h

theorem continuous_batch (hm : 2*r ≤ m) (n : ℕ) (o : Site) (t : ℝ) (c : Color) :
    Continuous (batch s r F n m o t c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (h.continuous_normalized hm _)

theorem total_step (hr : 1 ≤ r) (hm : 2*r ≤ m) (hn : 3*m ≤ n) (o : Site)
    (σ : SpinConfiguration 2) :
    total F n o σ ≤ ∑ i : Index n m,
      ∫ τ, total F m (center o i) τ ∂(updateLaw betaChi (move o (box (2*n))) σ).toMeasure := by
  have hm' : 1 ≤ m := by omega
  have hn' : 2*r ≤ n := by omega
  refine (cover_sum (o := o) hm' (f := fun x => F n o x σ)
    (fun _ hx => h.nonneg hn' hx σ)).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  unfold total
  rw [integral_finsetSum _ (fun _ hx => integrable _ (h.continuous hm hx))]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.inter_subset_right (s₁ := move o (box n)))
    fun _ hx _ => integral_nonneg (h.nonneg hm hx))
  have hy := center_mem hm' o i
  refine Finset.sum_le_sum fun x hx => ?_
  exact h.compare hm hn' hy (contents hy (by omega)) (Finset.mem_inter.mp hx).2
    (Finset.mem_inter.mp hx).1 σ

theorem sum_batch (hm : 2*r ≤ m) (n : ℕ) (o : Site) (t : ℝ) (μ : Law) :
    ∑ c, (∫ τ, batch s r F n m o t c τ ∂μ.toMeasure) =
      t * (weight s r m * ∑ i : Index n m, ∫ τ, total F m (center o i) τ ∂μ.toMeasure) := by
  rw [← Fintype.sum_fiberwise (color (n := n) (m := m))]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold batch
  have hi (i : Group n m c) : Integrable
      (fun τ => t * normalized s r F m (center o i.val) τ) μ.toMeasure :=
    (integrable μ (h.continuous_normalized hm _)).const_mul t
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [normalized,integral_const_mul]

theorem step (hs : Scale s β C) (hr : 1 ≤ r) (hm : 2*r ≤ m)
    (hn : 3*m ≤ n) (hg : 2 * colors * weight s r n ≤ weight s r m)
    (ht : 0 < t) (o : Site) (σ : SpinConfiguration 2) :
    2*t * normalized s r F n o σ ≤ colors⁻¹ *
      ∑ c, ∫ τ, batch s r F n m o t c τ ∂(updateLaw betaChi (move o (box (2*n))) σ).toMeasure := by
  rw [h.sum_batch hm,le_inv_mul_iff₀ colors_pos,normalized]
  calc
    _ = t * ((2 * colors * weight s r n) * total F n o σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hg (h.total_step hr hm hn o σ) (h.nonneg_total (by omega) o σ)
        (weight_pos hs hr (by omega : 1 ≤ m)).le) ht.le

end Control

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end
