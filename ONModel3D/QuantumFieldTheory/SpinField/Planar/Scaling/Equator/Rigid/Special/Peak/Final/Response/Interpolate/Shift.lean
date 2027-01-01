module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Interpolate.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A bounded series stays bounded after deleting its first
coefficient. At the endpoint, use the continuous right-hand value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset
open Source.Expansion (Series)
open scoped Topology ContDiff

namespace Difference

variable {A B C D K p r ε t : ℝ} {f g : ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ}

theorem Order.limit (h : Order n f a) : Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := by
  let P (x : ℝ) := ∑ i ∈ range (n+1), a i * x^i
  have hp : P 0 = f 0 := by
    unfold P
    rw [sum_range_succ',h.1]
    simp
  have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Continuous P := by unfold P; fun_prop
  have hh := (h.2.mul (ht.pow n)).add ((hc.tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0)))
  rw [hp,zero_mul,zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (show 0 < x from hx).ne'),sub_add_cancel]

theorem series_shift (h : Series K f) :
    ∃ A : ℝ, Series K (shift f A) ∧
      Tendsto (shift f A) (𝓝[>] 0) (𝓝 A) := by
  obtain ⟨a,ha,hs⟩ := h
  have hp : Series K (shift f (a 1)) := by
    refine ⟨tail a,fun j => ?_,fun t ht => ?_⟩
    · rw [tail,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^j)]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (ha _)
    by_cases hz : t = 0
    · subst t
      rw [← hasSum_nat_add_iff' 1,sum_range_one]
      simp [shift,tail]
    have hh := (hasSum_nat_add_iff' 1).mpr (hs (t/2) (by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [ht]))
    rw [sum_range_one,pow_zero,mul_one,← Source.Expansion.at_zero hs] at hh
    rw [shift,ite_eq_right hz]
    refine (hh.div_const (t/2)).congr_fun fun j => ?_
    rw [pow_succ,div_pow,tail]
    field_simp
  refine ⟨a 1,hp,?_⟩
  simpa only [shift,ite_true] using
    (hp.differentiableAt.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
