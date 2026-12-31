module

public import ONModel3D.StatisticalMechanics.Cylinder.Mass.Rotation
public import ONModel3D.StatisticalMechanics.Cylinder.High.Separated
import Mathlib.Tactic

/-! The information bound costs at most two cross sections. A power
chosen before the comparison pays this loss uniformly over all
admissible aspect ratios and over the whole field interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass

open MeasureTheory Filter High
open Stiffness.Slab (torusKernel)
open LeeYang (mean prior)
open scoped Topology

variable {N L a b d B : ℕ+} {β ρ m h h₀ δ : ℝ} {j : Fin N}

open Displacement (separation)

private theorem info (hj : j ≠ 0) (hβ : 0 ≤ β) (hL : 16 ≤ L.val)
    (hs : Selected.Size B.val L a b d) {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ z : Torus a b d, (1:ℝ)/3 * L.val ≤ (separation z : ℝ) →
      torusKernel 0 j β h (High.box a b d) z ≤ q) :
    I N a b d β h ≤ ((B.val:ℝ) * L.val)^4 * (penalty (6*β) * q) := by
  have ha := hL.trans hs.la
  have hJ (x : Torus a b d) : ∑ z, J β (High.box a b d) z x ≤ 6*β := by
    simp only [J_symm β (High.box a b d) _ x, J_sum]
    exact le_rfl
  have hp : 0 ≤ penalty (6*β) := by unfold penalty; positivity
  have hc : ((b.val * d.val : ℕ):ℝ) ≤ ((B.val:ℝ)*L.val)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul hs.ub hs.ud
  refine (information_bound (H := High.field N a b d h) (J_symm β _) (J_nonneg hβ _)
    hJ hq (plane_disjoint b d ha) (fun _ hx _ hy => plane_none ha hx hy)
    (fun _ hx _ hy => neighbors_apart ha hx hy) ?_).trans ?_
  · intro x hx y hy u v hu hv
    unfold High.field
    rw [kernel_eq hj]
    apply hf
    have hz : L.val ≤ 3 * separation (v-u) := (hs.la.trans
      (neighbors_far ha hx hy hu hv)).trans (Nat.mul_le_mul_left _ (le_max_left _ _))
    have hv' : (L.val:ℝ) ≤ 3 * (separation (v-u) : ℝ) := by exact_mod_cast hz
    linarith only [hv']
  · rw [plane_card, plane_card, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hc hc (by positivity) (by positivity)).trans_eq (by ring))
      (mul_nonneg hp hq)

theorem compare_axis (hβ : 0 ≤ β) (hj : j ≠ 0) (hs : Separated N β B h₀)
    (hδ : 0 < δ) (hd : δ < 1) (P : ℕ) :
    ∀ᶠ L in Shape.widths, ∀ a b d : ℕ+, Selected.Size B.val L a b d →
      ∀ h : ℝ, (L.val:ℝ)^(-2+δ) ≤ h → h ≤ h₀ →
      Compared N L a b d (2*a) b d β h (1/(L.val:ℝ)^P) := by
  let C := 8 * (B.val:ℝ)^4 * penalty (6*β)
  filter_upwards [hs hδ hd (by norm_num : (0:ℝ) < 1/3) hj (4+2*P+1),
    Skew.width_limit.eventually_ge_atTop C,
    (tendsto_PNat_val_atTop_atTop.mono_left Shape.widths_le).eventually
      (eventually_ge_atTop 16)] with L ht hC hL a b d hsize h hh hh'
  have hp := Shape.width_pos L
  have hb := info hj hβ hL hsize (by positivity : 0 ≤ 1/(L.val:ℝ)^(4+2*P+1))
    (fun z hz => (le_div_iff₀' (by positivity)).mpr (ht _ _ _ hsize _ hh hh' z hz))
  have he : 8 * I N a b d β h ≤ (1/(L.val:ℝ)^P)^2 := by
    refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    rw [pow_succ (L.val:ℝ) (4+2*P), pow_add (L.val:ℝ) 4, mul_comm 2 P, pow_mul]
    unfold C at hC
    field_simp
    linarith only [hC]
  have h1 : 1 ≤ (L.val:ℝ) := by exact_mod_cast L.pos
  have h2 : (1/(L.val:ℝ)^P)^2 ≤ 1 := pow_le_one₀ (by positivity)
    (div_le_one_of_le₀ (one_le_pow₀ h1) (by positivity))
  exact compare hsize.ea hsize.la (by positivity) (by linarith only [he,h2]) he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Mass
end
