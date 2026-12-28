module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Difference

/-! The two physical charges may differ. The radial derivative
then has a boundary term compensated by the unpaired labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening

open StatisticalMechanics PhaseDiagram
open NonGaussian.Bridge Sector
open XY (evaluation coefficient)
open XY.Current (ratePower monomial)

variable {V E : Type} [Fintype V] [Fintype E] (g : NonGaussian.Bridge.Graph V E)

variable [DecidableEq V]

def raw (o i : V) (A B : V → ℤ) (x : V) (q : V → ℝ) :=
  pair g (A + unit x - unit i) B x i q -
    pair g (A + unit x - unit o) (B - unit i + unit o) x i q

theorem continuous_raw (o i : V) (A B : V → ℤ) (x : V) :
    Continuous (raw g o i A B x) :=
  (continuous_pair g _ _ _ _).sub (continuous_pair g _ _ _ _)

theorem exchange_raw (o i : V) (A B : V → ℤ) (x : V) (q : V → ℝ) :
    exchange g (A + unit x - unit i) B x i q -
      exchange g (A + unit x - unit o) (B - unit i + unit o) x i q =
      ∑ y, g.jump x y * (raw g o i A B y q +
        raw g o i (A + unit x - unit y) (B + unit x - unit y) y q) := by
  rw [exchange,exchange,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [raw,raw,sub_add_cancel,show A + unit x - unit i - unit x + unit y =
    A + unit y - unit i by abel,show A + unit x - unit o - unit x + unit y =
      A + unit y - unit o by abel,
    show B - unit i + unit o + unit x - unit y = B + unit x - unit y - unit i + unit o by abel]
  ring

theorem raw_deriv (o i : V) (A B : V → ℤ) (x : V) (ho : x ≠ o)
    {q : V → ℝ} (hq : ∀ y, 0 < q y) :
    HasDerivAt (fun t => raw g o i A B x (Function.update q x t))
      ((if x = i then value g A q * value g B q else 0) +
        (∑ y, g.jump x y * (raw g o i A B y q +
          raw g o i (A + unit x - unit y) (B + unit x - unit y) y q)) -
        ((A x : ℝ) - B x) * raw g o i A B x q / (2 * q x)) (q x) := by
  have hd := (pair_deriv g (A + unit x - unit i) B x i hq).fun_sub
    (pair_deriv g (A + unit x - unit o) (B - unit i + unit o) x i hq)
  refine hd.congr_deriv ?_
  rw [← exchange_raw,raw]
  simp only [Pi.add_apply,Pi.sub_apply,Int.cast_add,Int.cast_sub,
    show unit x x = 1 by simp [unit],show unit o x = 0 by simp [unit,ho],Int.cast_one,Int.cast_zero]
  by_cases hx : x = i
  · subst x
    have he : pair g (A + unit i - unit i) B i i q = q i * (value g A q * value g B q) := by
      rw [add_sub_cancel_right,pair,base,Real.mul_self_sqrt (hq i).le]
    rw [he,ite_eq_left rfl,show unit i i = 1 by simp [unit],Int.cast_one]
    have ht := hq i
    field_simp
    ring
  · rw [ite_eq_right hx,show unit i x = 0 by simp [unit,hx],Int.cast_zero]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Opening
end
