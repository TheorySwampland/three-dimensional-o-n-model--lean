module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Charge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Four
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Interior

/-! Removal of a single charge gives the two pairings with their
correct multiplicities, also when two sites coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (link spinUnit)
open Collision.Odd (fourAt Between Near kernel_inv_at)

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {u r : ℝ} {n : ℕ} {p q v w : Site}

theorem site_nonneg (hν : Active ν) (z : UnitFn) (n : ℕ) (P N : List Site) :
    0 ≤ Cloud.site ν z n P N := hν.scaled_siteMoment_nonneg (spinUnit z n) P N

theorem site_pair (hν : Active ν) (z : UnitFn) (n : ℕ) (i j : Site) :
    Cloud.site ν z n [i] [j] = link ν z n i j := by
  rw [Cloud.site, hν.siteMoment_singleton, Complex.ofReal_re]
  rfl

theorem four_nonneg_at {ν : State} (hν : Active ν) (z : UnitFn)
    (n : ℕ) (Γ : Ring.Gauge) {u r : ℝ} (hu : 0 < u) (p q v w : Site)
    (hw : Between n r w) : 0 ≤ fourAt ν z n Γ u p q v w := by
  have hp : 0 < ‖point n w‖ := (half_pos hw.pos).trans_le hw.lower
  exact div_nonneg (div_nonneg (site_nonneg hν z n _ _) (Γ.pos hu).le)
    (Ring.Control.kernel_pos Γ (norm_pos_iff.mp hp).symm).le

theorem site_four_le (hν : Active ν) {A B : ℝ}
    (hpv : |link ν z n p v| ≤ A) (hqv : |link ν z n q v| ≤ A)
    (hpw : |link ν z n p w| ≤ B) (hqw : |link ν z n q w| ≤ B) :
    Cloud.site ν z n [p,q] [v,w] ≤ 2 * (A * B) := by
  have he : [v,w].erase w = [v] := by
    by_cases h : v = w
    · simp [h]
    rw [List.erase_cons_tail (show ¬(v == w) by simpa using h), List.erase_cons_head]
  have ht := hν.siteMoment_remove p [q] [v,w]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    List.erase_cons_head, he, hν.siteMoment_singleton, Complex.ofReal_re] at ht
  have hl : Cloud.site ν z n [p,q] [v,w] ≤
      link ν z n p v * link ν z n q w + link ν z n q v * link ν z n p w := by
    refine (mul_le_mul_of_nonneg_left ht (pow_nonneg (Ring.spinUnit_pos z n).le _)).trans_eq ?_
    simp only [link,List.length_cons,List.length_nil]
    ring
  have hb {x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : x * y ≤ A * B := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  rw [two_mul]
  exact hl.trans (add_le_add (hb hpv hqw) (hb hqv hpw))

variable {μ : Path}

theorem four_bound_at (h : Control μ z Γ) (hc : Γ.Comparable r 16)
    (hu : 0 < u) (hr : 16*u ≤ r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ p q v w : Site, Near n u p q v → Between n r w →
      |fourAt (μ n) z n Γ u p q v w| ≤ 2097152 := by
  filter_upwards [link_bound_at h hu,link_bound_at h (by linarith only [hu,hr] : 0 < r)]
    with n h₁ h₂ p q v w ha hw
  obtain ⟨hp,hq,_⟩ := ha.points_inside hr
  have hb := site_four_le (h.free n) (h₁ p v ha.first ha.between) (h₁ q v ha.second ha.between)
    (h₂ p w hp hw) (h₂ q w hq hw)
  obtain ⟨hk,hrate⟩ := kernel_inv_at hc hw
  rw [abs_of_nonneg (four_nonneg_at (h.free n) z n Γ hu p q v w hw),fourAt,div_le_iff₀ hk,
    div_le_iff₀ (Γ.pos hu)]
  refine hb.trans ?_
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp hrate) (Γ.pos hu).le
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
