module

public import Mathlib.Analysis.Calculus.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Interpolate.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Product
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Extract an arbitrary Taylor coefficient using successive right
difference quotients. The available interval shrinks by two at each step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset
open Source.Expansion (Series)
open scoped Topology ContDiff

namespace Difference

variable {A B C D K p r ε t : ℝ} {f g : ℝ → ℝ} {n : ℕ} {a : ℕ → ℝ}

def shift (f : ℝ → ℝ) (A : ℝ) (t : ℝ) := if t = 0 then A else (f (t/2)-f 0)/(t/2)

def tail (a : ℕ → ℝ) (n : ℕ) := a (n+1)/2^n

def Order (n : ℕ) (f : ℝ → ℝ) (a : ℕ → ℝ) :=
  f 0 = a 0 ∧ Tendsto (fun x => (f x - ∑ i ∈ range (n+1), a i * x^i)/x^n) (𝓝[>] 0) (𝓝 0)

theorem taylor (hf : ContDiff ℝ n f) :
    Order n f (fun i => iteratedDeriv i f 0 / i.factorial) := by
  refine ⟨by simp,?_⟩
  have ht := Real.taylor_tendsto convex_univ (mem_univ (0:ℝ)) hf.contDiffOn
  rw [nhdsWithin_univ] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' (.of_forall fun x => ?_)
  rw [taylor_within_apply,sub_zero]
  refine congrArg (· / x^n) (congrArg (f x - ·) (sum_congr rfl fun j _ => ?_))
  rw [iteratedDerivWithin_univ,smul_eq_mul]
  ring

theorem Order.next (h : Order (n+1) f a) : Order n (shift f (a 1)) (tail a) := by
  have hh : Tendsto (fun x : ℝ => x/2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).div_const 2
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact half_pos (show 0 < x from hx)
  refine ⟨by simp [shift,tail],?_⟩
  have hm := (h.2.comp hh).div_const ((2:ℝ)^n)
  rw [zero_div] at hm
  refine hm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 < x := hx
  have hs : (∑ i ∈ range (n+1+1), a i * (x/2)^i) =
      f 0 + (∑ i ∈ range (n+1), tail a i*x^i)*(x/2) := by
    rw [sum_range_succ',h.1,pow_zero,mul_one,add_comm,sum_mul]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    rw [pow_succ,div_pow,tail]
    ring
  rw [Function.comp_apply,shift,ite_eq_right hx'.ne',hs,pow_succ,div_pow]
  field_simp
  ring

end Difference

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
