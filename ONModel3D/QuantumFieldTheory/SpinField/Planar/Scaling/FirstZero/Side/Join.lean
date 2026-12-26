module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Join.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Small.Lower

/-! A nonzero intermediate window has a positive eventual covariance.
The diagonal estimate transfers vanishing through this window, even
when the two outer supports overlap or meet the concentration point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {U : Tail} {x : Point 2} {f : ℕ → RealTest} {u v w : RealTest}

theorem join (h : Orbit.Sample ν S z μ Δ U) (hf : Concentrates f x)
    (hu : Window u) (hv : Window v) (hw : Window w) (hne : w ≠ 0)
    (ha : Vanish μ f u w) (hb : Vanish μ f w v) : Vanish μ f u v := by
  have hd : 0 < Δ := by linarith only [h.lower]
  have hd' : Δ < 3/2 := by linarith only [h.upper]
  obtain ⟨c,hc,hl⟩ := lower h.unit hd hd' hf hw hne
  obtain ⟨C,_,hC⟩ := Pencil.price_bound h.unit hd hd' (window_add hu hv)
  unfold Vanish at ha hb ⊢
  have ht := ((ha.add hb).const_mul (2*C)).div_const c
  rw [zero_add, mul_zero, zero_div] at ht
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hl,ht.eventually_lt_const hε] with n hn he
  have hp := hf.window n
  have nonneg {a b : RealTest} (ha : Window a) (hb : Window b) :
      0 ≤ (moment μ [f n,f n] [a,b]).re :=
    h.regular.stable.nonneg [⟨f n,hp⟩,⟨f n,hp⟩] [⟨a,ha⟩,⟨b,hb⟩]
  have hprice : (moment μ [f n] [u+v]).re ≤ C := by
    have hp' := hC (f n) hp
    rw [(hf.1 n).2.2, mul_one] at hp'
    exact (Complex.re_le_norm _).trans hp'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (nonneg hu hv)]
  refine lt_of_le_of_lt ((le_div_iff₀ hc).mpr ?_) he
  exact (mul_le_mul_of_nonneg_left hn (nonneg hu hv)).trans
    ((join_bound h hp hu hv hw (hc.trans_le hn)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprice zero_le_two)
        (add_nonneg (nonneg hu hw) (nonneg hw hv))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side
