module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Jensen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Definition

/-! # Transferring the spatial sum through the parent update -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Equator.Window
open Equator.Window.Ramp.Budget.Trial.Spatial (Reading Scale total normalized normalized_eq
  weight_pos cardinal size size_pos integrable color center_mem contents Color center Index Group
  Law batch cover_sum colors_pos colors jensen_update)
open scoped Topology

variable {b : Length.Band} {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}
variable {F : Reading} {k : ℕ} {t L : ℝ}

namespace Control

variable (h : Control b s C r F)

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
    Equator.Window.Ramp.Budget.Trial.Spatial.average F n o σ ≤ 2 := by
  have hv : 0 < ((move o (box n)).card : ℝ) := by rw [cardinal]; exact size_pos _
  rw [Equator.Window.Ramp.Budget.Trial.Spatial.average,div_le_iff₀ hv]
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
    (∫ σ, normalized s r F n o σ ∂(reference b n o).toMeasure) ≤ C := by
  have ha := hs.positive _ hr
  have hb := hs.positive n (by omega)
  have hc := size_pos n
  unfold normalized total
  rw [integral_const_mul,integral_finsetSum _ (fun _ hx => integrable _ (h.continuous hn hx))]
  refine (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun _ hx => h.first hn hx)) (weight_pos hs hr (by omega : 1 ≤ n)).le).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,cardinal,
    Equator.Window.Ramp.Budget.Trial.Spatial.weight]
  change _ * (size n * _) = _
  field_simp

theorem continuous_batch (hm : 2*r ≤ m) (n : ℕ) (o : Site) (t : ℝ) (c : Color) :
    Continuous (batch s r F n m o t c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (h.continuous_normalized hm _)

theorem total_step (hr : 1 ≤ r) (hm : 2*r ≤ m) (hn : 3*m ≤ n) (o : Site)
    (σ : SpinConfiguration 2) :
    total F n o σ ≤ ∑ i : Index n m,
      ∫ τ, total F m (center o i) τ ∂(updateLaw b (move o (box (2*n))) σ).toMeasure := by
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
      t * (Equator.Window.Ramp.Budget.Trial.Spatial.weight s r m * ∑ i : Index n m, ∫ τ, total F m (center o i) τ ∂μ.toMeasure) := by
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
    (hn : 3*m ≤ n) (hg : 2 * colors * Equator.Window.Ramp.Budget.Trial.Spatial.weight s r n ≤
      Equator.Window.Ramp.Budget.Trial.Spatial.weight s r m)
    (ht : 0 < t) (o : Site) (σ : SpinConfiguration 2) :
    2*t * normalized s r F n o σ ≤ colors⁻¹ *
      ∑ c, ∫ τ, batch s r F n m o t c τ ∂(updateLaw b (move o (box (2*n))) σ).toMeasure := by
  rw [h.sum_batch hm,le_inv_mul_iff₀ colors_pos,normalized]
  calc
    _ = t * ((2 * colors * Equator.Window.Ramp.Budget.Trial.Spatial.weight s r n) * total F n o σ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hg (h.total_step hr hm hn o σ) (h.nonneg_total (by omega) o σ)
        (weight_pos hs hr (by omega : 1 ≤ m)).le) ht.le

end Control

open LayerBridge.Surface (Updates)

variable {μ : Law} {D : Finset Site} {X : SpinConfiguration 2 → ℝ}
    {Y : Color → SpinConfiguration 2 → ℝ}

theorem jensen (hu : Updates b D μ)
    (hx : Continuous X) (hy : ∀ c, Continuous (Y c))
    (hs : ∀ σ, X σ ≤ colors⁻¹ * ∑ c, ∫ τ, Y c τ ∂(updateLaw b D σ).toMeasure)
    (hb : ∀ c, (∫ τ, Real.exp (Y c τ) ∂μ.toMeasure) ≤ L) :
    (∫ σ, Real.exp (X σ) ∂μ.toMeasure) ≤ L := by
  let Z (c : Color) (σ : SpinConfiguration 2) :=
    ∫ τ, Real.exp (Y c τ) ∂(updateLaw b D σ).toMeasure
  have hi (c) : Integrable (Z c) μ.toMeasure :=
    hu.integrable (integrable μ (hy c).rexp)
  have hm (c) : (∫ σ, Z c σ ∂μ.toMeasure) ≤ L :=
    (hu.integral (integrable μ (hy c).rexp)).symm.trans_le (hb c)
  refine (integral_mono (integrable μ hx.rexp)
    ((integrable_finsetSum Finset.univ (fun c _ => hi c)).const_mul colors⁻¹)
    (fun σ => jensen_update _ hy (hs σ))).trans ?_
  rw [integral_const_mul,integral_finsetSum _ (fun c _ => hi c)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => hm c))
    (inv_pos.mpr colors_pos).le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ colors_pos.ne' L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial
end
