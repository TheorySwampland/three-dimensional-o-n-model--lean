module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The susceptibility in the direction of a site profile and its deficit along a ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang
open ExternalField.Decay (graphAction continuous_coord)
open Stiffness.Slab (profile covariance_sum)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem action_ray (b : V → ℝ) (t : ℝ) :
    A.action (t • b) = fun σ => A.action 0 σ + t * projection b A.i σ := by
  funext σ
  simp [Frame.action, graphAction, profile, projection, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc, add_assoc]

theorem deriv_mean {F : (V → Spin N) → ℝ} (hF : Continuous F) (b : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => mean (A.action (s • b)) F)
      (∑ y, b y * covariance (A.action (t • b)) F (fun σ => (σ y).val A.i)) t := by
  rw [← covariance_sum (continuous_action A _) hF]
  simp only [action_ray]
  exact mean_deriv (continuous_action A _) hF (continuous_projection _ _) t

theorem m_deriv (b : V → ℝ) (x : V) (t : ℝ) : HasDerivAt (fun s : ℝ => A.m (s • b) x)
    (∑ y, b y * (A.T (t • b) x y - A.defect (t • b) x y)) t := by
  simp only [Frame.defect, sub_sub_cancel]
  exact deriv_mean A (continuous_coord x A.i) b t

theorem continuous_T (b : V → ℝ) (x y : V) :
    Continuous (fun t : ℝ => A.T (t • b) x y) :=
  continuous_iff_continuousAt.mpr fun t =>
    (deriv_mean A ((continuous_coord x A.j).mul (continuous_coord y A.j)) b t).continuousAt

theorem continuous_defect (b : V → ℝ) (x y : V) :
    Continuous (fun t : ℝ => A.defect (t • b) x y) := by
  have hc (z : V) : Continuous (fun t : ℝ => A.m (t • b) z) :=
    continuous_iff_continuousAt.mpr fun t => (m_deriv A b z t).continuousAt
  have h := (continuous_iff_continuousAt.mpr fun t =>
    (deriv_mean A ((continuous_coord x A.i).mul (continuous_coord y A.i)) b t).continuousAt)
  exact (continuous_T A b x y).sub (h.sub ((hc x).mul (hc y)))

def row (b : V → ℝ) (x : V) (t : ℝ) := ∑ y, b y * A.T (t • b) x y

def loss (b : V → ℝ) (x : V) (t : ℝ) := ∑ y, b y * A.defect (t • b) x y

theorem m_row (b : V → ℝ) (x : V) (t : ℝ) : A.m (t • b) x = t * row A b x t := by
  simp only [ward, row, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_assoc]

theorem continuous_row (b : V → ℝ) (x : V) : Continuous (row A b x) :=
  continuous_finsetSum _ fun y _ => (continuous_T A b x y).const_mul _

theorem continuous_loss (b : V → ℝ) (x : V) : Continuous (loss A b x) :=
  continuous_finsetSum _ fun y _ => (continuous_defect A b x y).const_mul _

theorem loss_nonneg (hf : ∀ x, 0 ≤ f x) (x : V) (t : ℝ) : 0 ≤ loss A f x t :=
  Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (defect_nonneg A _ x y)

theorem row_deriv (b : V → ℝ) (x : V) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (row A b x) (-(loss A b x t) / t) t := by
  have hd := (m_deriv A b x t).fun_div (hasDerivAt_id' t) ht.ne'
  have he : HasDerivAt (fun s : ℝ => A.m (s • b) x / s) (-(loss A b x t) / t) t := by
    refine hd.congr_deriv ?_
    rw [m_row, row, loss]
    simp only [mul_sub, Finset.sum_sub_distrib]
    field_simp
    ring
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with s hs
  rw [m_row, mul_div_cancel_left₀ _ hs.ne']

theorem row_le_source (hf : ∀ x, 0 ≤ f x) (x : V) {t : ℝ} (ht : 0 ≤ t) :
    row A f x t ≤ A.source f x := by
  have h : AntitoneOn (row A f x) (Set.Ici 0) := by
    have h' : ∀ s ∈ interior (Set.Ici (0 : ℝ)), 0 < s := by simp
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (continuous_row A f x).continuousOn
      (fun s hs => (row_deriv A f x (h' s hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    rw [(row_deriv A f x (h' s hs)).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (loss_nonneg A hf _ _)) (h' s hs).le
  simpa only [row, zero_smul, Frame.source, Frame.K] using h (show 0 ∈ Set.Ici (0 : ℝ) from le_rfl) ht ht

theorem m_le_source (hf : ∀ x, 0 ≤ f x) (x : V) : A.m f x ≤ A.source f x := by
  simpa only [row, one_smul, ← ward] using row_le_source A hf x zero_le_one

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
