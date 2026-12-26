module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Four.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Link
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Interior

/-! Control the two negative legs separately. The first is at the
inner radius and the second at the radius of the new ring. Neither
the separation of the positive legs nor the exterior data enter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter NonGaussian
open Harmonic.Spatial (point)
open Collision.Ring (link)

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ u r : ℝ} {n : ℕ} {p q v w : Site}

private theorem site_four_le (hν : IsFreeBoundaryState betaChi ν) {A B : ℝ}
    (hpv : |link ν z n p v| ≤ A) (hqv : |link ν z n q v| ≤ A)
    (hpw : |link ν z n p w| ≤ B) (hqw : |link ν z n q w| ≤ B) :
    Cloud.site ν z n [p,q] [v,w] ≤ 2 * (A * B) := by
  let s (y : Site) := max |link ν z n p y| |link ν z n q y|
  have hs : 0 ≤ s := fun y => le_max_of_le_left (abs_nonneg _)
  have he (x : Site) (hx : x ∈ [p,q]) (y : Site) (_ : y ∈ [v,w]) :
      link ν z n x y ≤ 1 * s y := by
    rw [one_mul]
    rcases List.mem_cons.mp hx with rfl|h
    · exact le_max_of_le_left (le_abs_self _)
    rw [List.mem_singleton.mp h]
    exact le_max_of_le_right (le_abs_self _)
  have h₀ := Cloud.site_bound hν z n [p,q] [v,w] (fun _ => 1) s
    (fun _ => zero_le_one) hs he
  have hv : s v ≤ A := max_le hpv hqv
  have hw : s w ≤ B := max_le hpw hqw
  have h₁ : Cloud.site ν z n [p,q] [v,w] ≤ 2 * (s v * s w) := by
    simpa only [List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,show (((0+1+1:ℕ).factorial):ℝ) = 2 by norm_num] using h₀
  exact h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul hv hw (hs w) ((hs v).trans hv))
    zero_le_two)

theorem four_bound_at (h : Ring.Control ν z Γ) (hc : Γ.Comparable r 16)
    (hu : 0 < u) (hr : 16*u ≤ r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ p q v w : Site, Near n u p q v → Between n r w →
      |fourAt ν z n Γ u p q v w| ≤ 2097152 := by
  filter_upwards [link_bound_at h hu,link_bound_at h (by linarith only [hu,hr] : 0 < r)]
    with n h₁ h₂ p q v w ha hw
  obtain ⟨hp,hq,_⟩ := ha.points_inside hr
  have hb := site_four_le h.free (h₁ p v ha.first ha.between) (h₁ q v ha.second ha.between)
    (h₂ p w hp hw) (h₂ q w hq hw)
  obtain ⟨hk,hrate⟩ := kernel_inv_at hc hw
  rw [abs_of_nonneg (four_nonneg_at h.free z n Γ hu p q v w hw),fourAt,div_le_iff₀ hk,
    div_le_iff₀ (Γ.pos hu)]
  refine hb.trans ?_
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk).mp hrate) (Γ.pos hu).le
  linarith only [he]

theorem four_bound (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : 0 < u) (hr : 16*u ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ p q v w : Site, Near n u p q v → Between n r w →
      |four ν z n Δ u p q v w| ≤ 2097152 :=
  four_bound_at (h.control hg) (h.comparable (by linarith only [hu,hr] : 0 < r)) hu hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
