module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Successive pole readings

On the positive ray through each unit vector the leading coefficient is
read by multiplying by the corresponding power of the radius. Once the
two higher coefficients vanish, the remaining one is independent of the
ray. No uniformity in the angular variable is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Multipole


variable {f g a : Space → ℝ} {R : ℝ} {y : Space}

def Reading (f : Space → ℝ) (j : ℕ) (a : Space → ℝ) : Prop :=
  ∀ y, ‖y‖ = 1 → Tendsto (fun t : ℝ => t^j * f (t • y)) (𝓝[>] 0) (𝓝 (a y))

def Silent (f : Space → ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 3 → ∀ a, Reading f j a →
    (j = 1 → ∀ u v, ‖u‖ = 1 → ‖v‖ = 1 → a u = a v) →
    ∀ y, ‖y‖ = 1 → a y = 0

theorem Bounded.read (hg : Bounded g R) (hr : 0 < R) {j : ℕ} (hj : j ≠ 0)
    (hy : ‖y‖ = 1) :
    Tendsto (fun t : ℝ => t^j * g (t • y)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hC⟩ := hg
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (ht.pow j).mul_const C
  rw [zero_pow hj,zero_mul] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [Ioo_mem_nhdsGT hr] with t ht
  have he : ‖t • y‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hy,mul_one]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (pow_pos ht.1 _)]
  exact mul_le_mul_of_nonneg_left (hC _ (ht.1.trans_eq he.symm) (he.trans_lt ht.2))
    (pow_nonneg ht.1.le _)

theorem Expansion.remove (h : Expansion f g R) (hg : Bounded g R)
    (hr : 0 < R) (hs : Silent f) {x : Space} (hx : 0 < ‖x‖) (hu : ‖x‖ < R) :
    f x = g x := by
  obtain ⟨A,B,C,h⟩ := h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Reading f 3 C := by
    intro y hy
    have hl := ((((ht.pow 2).const_mul A).add (ht.const_mul (B y))).add_const (C y)).add
      (hg.read hr (by decide : 3 ≠ 0) hy)
    simp only [zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have he := h y hy t ht.1 ht.2
    unfold Poly at he
    linarith only [he]
  have hc' := hs 3 (by decide) le_rfl C hc (by simp)
  have hb : Reading f 2 B := by
    intro y hy
    have hl := ((ht.const_mul A).add_const (B y)).add (hg.read hr (by decide : 2 ≠ 0) hy)
    simp only [mul_zero,zero_add,add_zero] at hl
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have he := h y hy t ht.1 ht.2
    rw [Poly,hc' y hy] at he
    apply mul_left_cancel₀ ht.1.ne'
    linarith only [he]
  have hb' := hs 2 (by decide) (by decide) B hb (by simp)
  have ha : Reading f 1 (fun _ => A) := by
    intro y hy
    have hl := (hg.read hr (by decide : 1 ≠ 0) hy).add_const A
    rw [zero_add] at hl
    refine hl.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht
    have he := h y hy t ht.1 ht.2
    rw [Poly,hc' y hy,hb' y hy] at he
    apply mul_left_cancel₀ (sq_pos_of_pos ht.1).ne'
    linarith only [he]
  let u := ‖x‖⁻¹ • x
  have hn : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),
      inv_mul_cancel₀ hx.ne']
  have ha' : A = 0 := hs 1 le_rfl (by decide) _ ha (by simp) u hn
  have he := h u hn ‖x‖ hx hu
  rw [show ‖x‖ • u = x from smul_inv_smul₀ hx.ne' x,Poly,hc' u hn,hb' u hn,ha',
    zero_mul,zero_mul,zero_add,zero_add] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hx.ne'))

end Multipole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
