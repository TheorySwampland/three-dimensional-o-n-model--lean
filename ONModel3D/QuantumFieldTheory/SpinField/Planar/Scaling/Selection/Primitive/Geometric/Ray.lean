module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Geometric.Layer
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Tactic.Positivity

/-! Convergence on every complex line in a nonempty open set of
directions forces absolute convergence of the formal series. A Baire
argument gives a uniform geometric bound on a smaller ball. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric

open Selection.Branch
open UniqueCFT.Rigidity.Approx (Conv)

theorem disk_estimate {x : PowerSeries ℂ} (hx : Conv x) :
    ∃ k : ℕ, ∀ n, ‖PowerSeries.coeff n x‖ ≤ (k+1 : ℝ) * (k+1 : ℝ)^n := by
  obtain ⟨r,hr,B,hb⟩ := hx
  obtain ⟨k,hk⟩ := exists_nat_gt (max B r⁻¹)
  have h1 : B ≤ (k+1 : ℝ) :=
    (le_max_left _ _).trans (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  have h2 : r⁻¹ ≤ (k+1 : ℝ) :=
    (le_max_right _ _).trans (hk.le.trans (le_add_of_nonneg_right zero_le_one))
  refine ⟨k,fun n => ?_⟩
  have hh := hb {Finsupp.single () n}
  rw [Finset.sum_singleton,Finsupp.degree_single] at hh
  calc
    _ ≤ B * (r⁻¹)^n := by
      rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos hr n)]
      exact hh
    _ ≤ _ := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 n) (by positivity) (by positivity)

variable {β : Type} [Fintype β]

theorem conv_of_lines {p : MvPowerSeries β ℂ} {s : Set (β → ℂ)}
    (ho : IsOpen s) (hn : s.Nonempty) (hc : ∀ w ∈ s, Conv (line w p)) : Conv p := by
  let T (k : ℕ) := {w : β → ℂ | ∀ n, ‖PowerSeries.coeff n (line w p)‖ ≤
    (k+1 : ℝ) * (k+1 : ℝ)^n}
  have ht (k) : IsClosed (T k) := by
    unfold T
    simp_rw [line_coeff,Set.ofPred_forall]
    exact isClosed_iInter fun _ =>
      isClosed_le (MvPolynomial.continuous_eval _).norm continuous_const
  have hs : s ⊆ ⋃ k, T k := fun w hw => Set.mem_iUnion.mpr (disk_estimate (hc w hw))
  have hi : ∃ k, (interior (T k)).Nonempty := by
    by_contra! h
    have he := interior_iUnion_of_isClosed ht fun k => (ht k).isNowhereDense_iff.mpr (h k)
    exact hn.ne_empty (Set.eq_empty_of_subset_empty (he ▸ (interior_maximal hs ho)))
  obtain ⟨k,a,ha⟩ := hi
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ha)
  apply conv_of_estimate (half_pos hr) (show 0 ≤ (k+1 : ℝ) by positivity)
    (show 0 < (k+1 : ℝ) by positivity)
  exact fun d => layer_bound p d hr (by positivity) a fun y hy => hball hy d.degree

theorem conv_of_generic_lines {p D : MvPowerSeries β ℂ} (hD : D ≠ 0)
    (hc : ∀ w, line w D ≠ 0 → Conv (line w p)) : Conv p := by
  have he : ∃ w, line w D ≠ 0 := by
    by_contra! h
    exact hD (line_ext fun w => (h w).trans (map_zero _).symm)
  obtain ⟨w,hw⟩ := he
  have hn : ∃ n, PowerSeries.coeff n (line w D) ≠ 0 := by
    by_contra! h
    exact hw (PowerSeries.ext fun n => (h n).trans (map_zero _).symm)
  obtain ⟨n,hn⟩ := hn
  let s := {y | MvPolynomial.eval y (layer D n) ≠ 0}
  have hs : IsOpen s := isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  rw [line_coeff] at hn
  refine conv_of_lines hs ⟨w,hn⟩ fun y hy => hc y ?_
  intro hz
  exact hy (by rw [← line_coeff,hz,map_zero])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Geometric
