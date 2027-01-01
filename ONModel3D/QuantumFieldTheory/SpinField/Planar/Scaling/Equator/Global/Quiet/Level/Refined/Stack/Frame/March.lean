module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Frame.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Fan.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Increasing the angle of the marker increases the tangential
coordinate in the common chord chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

namespace Portal

open Set Real Metric Biarc
open Bow.Fan (Chart Steady Sweep Wide radialSize)
open Latitude (widths belt)
open scoped RealInnerProductSpace

variable {o a b c r t m j E θ R χ ε : ℝ} {g : Chart} {z w k : ℂ}

variable {F : ℝ → ℂ} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ}
    {φ C β : ℝ} {X Y : ℝ → Set ℂ}

private theorem both (v : View E θ a ε g b c F Q T V M N)
    (k : Exact E θ a g b c Q T V M N) (he : 1 ≤ E) (hε : ε ≤ 1)
    (ha : a ∈ Ioc (0:ℝ) (1/10^6)) (hb : |b| ≤ 1/10^6)
    (hθ : θ ∈ belt) (s : Sweep C β X Y g) (d : Wide θ g)
    (hr : r ∈ widths) (hi : |radialSize θ g r-r| ≤ 1/1000)
    (hf : F r = P g r b φ) (hχ : χ ∈ Ioc (0:ℝ) (1/10000)) :
    Q r (lift (orbit (θ,r)) (P g r b (φ+χ))) 1 + a ∈ Icc (χ/1000) (1000*χ) ∧
    -(Q r (lift (orbit (θ,r)) (P g r b (φ-χ))) 1 + a) ∈ Icc (χ/1000) (1000*χ) := by
  let o := orbit (θ,r)
  let R := size g r b
  let z := P g r b φ
  let w := P g r b (φ+χ)
  have ho : o ∈ Icc (1:ℝ) 3 := Bow.Fan.zoom hθ hr
  have ho' := zero_lt_one.trans_le ho.1
  have hp : 0 < g.radius r := lt_of_lt_of_le (by norm_num) (d.size r hr).1
  have hs := (s.rim r hr).start
  have hz : z ∈ sphere (axis g r b) R := P_edge hp hs b φ
  have hw : w ∈ sphere (axis g r b) R := P_edge hp hs b (φ+χ)
  have ht : |T r| ≤ 10 := by
    refine tangent_bound ⟨?_,?_⟩ ha ((v.near_left.1 r hr).trans ?_)
    · linarith only [(abs_le.mp hi).1,hr.1]
    · linarith only [(abs_le.mp hi).2,hr.2]
    exact (mul_le_of_le_one_left ha.1.le hε).trans ha.2
  have hm := (v.tilt_left.1 r hr).trans ((mul_le_of_le_one_left ha.1.le hε).trans ha.2)
  have hn := normal_unit hp hs
  have hc : ‖axis g r b‖ ≤ 1/50 := by
    unfold axis
    refine (norm_add_le ..).trans ?_
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs]
    linarith only [d.small r hr,hb]
  have hR : R ∈ Icc (2/25:ℝ) (51/100) := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hu
    have hk : R^2 = (g.radius r)^2+b^2 := Real.sq_sqrt (by positivity)
    refine ⟨le_of_sq_le_sq ?_ (size_pos hp b).le,le_of_sq_le_sq ?_ (by norm_num)⟩
    · linarith only [hk,pow_le_pow_left₀ (by norm_num) (d.size r hr).1 2,sq_nonneg b]
    linarith only [hk,hu,pow_le_pow_left₀ hp.le (d.size r hr).2 2]
  have hd : ‖w-z‖ ≤ R*χ := by
    simpa only [abs_of_pos hχ.1] using arc_length hp hs φ χ b
  obtain ⟨l,hl,_,hl'⟩ := k.1
  have hlp := (one_div_pos.mpr (zero_lt_one.trans_le he)).trans_le (hl r hr).1
  have hj : Q r (pole o (axis g r b) R) = l r • triple (T r) (-M r) 1 :=
    identify ho' hn (hl' r hr)
  have hq : Q r (lift o z) = place a := by simpa only [hf] using v.point r hr
  have hbound := factor_bound ho' (size_pos hp b) ha hz hq hj
  have hsize : 2/25 ≤ o*R := (hR.1).trans (le_mul_of_one_le_left (size_pos hp b).le ho.1)
  constructor
  · refine ordered ha ht hm hχ.1 hsize ⟨hlp,hbound⟩ ?_ ?_
    · rw [← hq,← map_sub,LinearIsometryEquiv.norm_map]
      exact size_growth ho hc hR hz hw hχ hd
    rw [← hq,← hj,← v.orientation r hr,(Q r).inner_map_map]
    exact sign_growth ho hc hR hz hw hχ hd (arc_value hp hs φ χ b)

  let y := P g r b (φ-χ)
  have hy : y ∈ sphere (axis g r b) R := P_edge hp hs b _
  have hd' : ‖z-y‖ ≤ R*χ := by
    simpa only [abs_of_pos hχ.1,sub_add_cancel] using arc_length hp hs (φ-χ) χ b
  refine reverse_ordered ha ht hm hχ.1 hsize ⟨hlp,hbound⟩ ?_ ?_
  · rw [← hq,← map_sub,LinearIsometryEquiv.norm_map]
    exact size_growth ho hc hR hy hz hχ hd'
  rw [← hq,← hj,← v.orientation r hr,(Q r).inner_map_map]
  apply sign_growth ho hc hR hy hz hχ hd'
  simpa only [sub_add_cancel] using arc_value hp hs (φ-χ) χ b

theorem View.march (v : View E θ a ε g b c F Q T V M N)
    (k : Exact E θ a g b c Q T V M N) (he : 1 ≤ E) (hε : ε ≤ 1)
    (ha : a ∈ Ioc (0:ℝ) (1/10^6)) (hb : |b| ≤ 1/10^6)
    (hθ : θ ∈ belt) (s : Sweep C β X Y g) (d : Wide θ g)
    (hr : r ∈ widths) (hi : |radialSize θ g r-r| ≤ 1/1000)
    (hf : F r = P g r b φ) (hχ : χ ∈ Ioc (0:ℝ) (1/10000)) :
    Q r (lift (orbit (θ,r)) (P g r b (φ+χ))) 1 + a ∈ Icc (χ/1000) (1000*χ) :=
  (both v k he hε ha hb hθ s d hr hi hf hχ).1

theorem View.reverse_march (v : View E θ a ε g b c F Q T V M N)
    (k : Exact E θ a g b c Q T V M N) (he : 1 ≤ E) (hε : ε ≤ 1)
    (ha : a ∈ Ioc (0:ℝ) (1/10^6)) (hb : |b| ≤ 1/10^6)
    (hθ : θ ∈ belt) (s : Sweep C β X Y g) (d : Wide θ g)
    (hr : r ∈ widths) (hi : |radialSize θ g r-r| ≤ 1/1000)
    (hf : F r = P g r b φ) (hχ : χ ∈ Ioc (0:ℝ) (1/10000)) :
    -(Q r (lift (orbit (θ,r)) (P g r b (φ-χ))) 1 + a) ∈ Icc (χ/1000) (1000*χ) :=
  (both v k he hε ha hb hθ s d hr hi hf hχ).2

end Portal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
end
