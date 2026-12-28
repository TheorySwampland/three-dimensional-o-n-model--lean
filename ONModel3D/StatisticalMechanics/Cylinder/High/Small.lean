module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Plane
public import ONModel3D.StatisticalMechanics.Cylinder.High.Information
import Mathlib.Tactic

/-! Summing the single-site cost over both opposite layers uses exactly the fourth power of the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

def field (N L b d : ℕ+) (h : ℝ) : Torus L b d → SpinSpace N :=
  fun _ => h • (Direction.north N).val

def I (N L b d : ℕ+) (β h : ℝ) :=
  information (J β (box L b d)) (field N L b d h)
    (plane b d (0 : ZMod L.val)) (plane b d (antipode L))

theorem I_bound {j : Fin N} (hj : j ≠ 0) (hβ : 0 ≤ β) (hL : 16 ≤ L.val)
    (hε : 0 < ε) (hb : b = L ∨ b = 2*L) (hd : d = L ∨ d = 2*L)
    (hf : ∀ z : Torus L b d, L.val ≤ 3*z.1.valMinAbs.natAbs →
      (L.val:ℝ)^4 * Stiffness.Slab.torusKernel 0 j β h (box L b d) z ≤ ε) :
    I N L b d β h ≤ 16 * penalty (6*β) * ε := by
  have hp := Shape.width_pos L
  have hJ (x : Torus L b d) : ∑ z, J β (box L b d) z x ≤ 6*β := by
    simp only [J_symm β (box L b d) _ x, J_sum]
    exact le_rfl
  have hn : 0 ≤ penalty (6*β) := by unfold penalty; positivity
  have hcard (r : ℕ+) (hr : r = L ∨ r = 2*L) : (r.val:ℝ) ≤ 2 * L.val := by
    rcases hr with rfl | rfl
    · linarith
    exact (Excess.twice_val L).le
  have hc : ((b.val * d.val : ℕ):ℝ) ≤ 4 * (L.val:ℝ)^2 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul (hcard b hb) (hcard d hd) (by positivity) (by positivity)).trans_eq
      (by ring)
  refine (information_bound (H := field N L b d h) (J_symm β _) (J_nonneg hβ _)
    hJ (by positivity : 0 ≤ ε / (L.val:ℝ)^4) (plane_disjoint b d hL)
    (fun _ hx _ hy => plane_none hL hx hy)
    (fun _ hx _ hy => neighbors_apart hL hx hy) ?_).trans ?_
  · intro x hx y hy u v hu hv
    unfold field
    rw [kernel_eq hj, le_div_iff₀ (by positivity), mul_comm]
    exact hf _ (neighbors_far hL hx hy hu hv)
  · rw [plane_card, plane_card]
    refine le_trans (b := (4*(L.val:ℝ)^2) * (4*(L.val:ℝ)^2 *
      (penalty (6*β) * (ε / (L.val:ℝ)^4)))) ?_ ?_
    · gcongr
    exact le_of_eq (by field_simp; ring)

theorem FieldTail.small {j : Fin N} {s : ℕ+ → ℝ} (ht : FieldTail j β s)
    (hj : j ≠ 0) (hβ : 0 ≤ β) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in Shape.widths, ∀ b d : ℕ+, (b = L ∨ b = 2*L) → (d = L ∨ d = 2*L) →
      I N L b d β (s L) ≤ ε := by
  have hn : 0 ≤ penalty (6*β) := by unfold penalty; positivity
  have hp : 0 < 16*penalty (6*β) + 1 := by positivity
  have hs := div_pos hε hp
  filter_upwards [ht _ hs, (tendsto_PNat_val_atTop_atTop.mono_left Shape.widths_le).eventually
    (eventually_ge_atTop 16)] with L ht' hL b d hb hd
  refine (I_bound hj hβ hL hs hb hd (ht' b d hb hd)).trans ?_
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hs.le).trans_eq
    (mul_div_cancel₀ ε hp.ne')

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
