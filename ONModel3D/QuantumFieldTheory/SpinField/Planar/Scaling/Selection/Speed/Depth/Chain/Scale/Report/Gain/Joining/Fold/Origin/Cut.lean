module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A square box cutoff absorbs every fixed exponential normalization in a family of bounded probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Real Reference Meet.Reading
open scoped Topology RealInnerProductSpace

theorem square {u d : ℝ} (hu : 0 < u) (hd : 0 < d) :
    Tendsto (fun n : ℕ => u^n * exp (-(d*(n^2+1:ℕ)))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
    (.of_forall fun n => mul_nonneg (pow_pos hu _).le (exp_pos _).le) ?_
  have he : ∀ᶠ n : ℕ in atTop, 1 + log u ≤ d * (n:ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually (eventually_ge_atTop _)
  filter_upwards [he] with n hn
  have ha : u ^ n = exp ((n:ℝ) * log u) := by rw [exp_natCast_mul,exp_log hu]
  rw [ha,← exp_add,Function.comp_apply,exp_le_exp,Nat.cast_add,Nat.cast_one,Nat.cast_pow]
  nlinarith only [hd,mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x)
    {X : Hilbert q} {V : ℕ → Hilbert q} {u a : ℝ}

theorem cut (hu : 0 < u)
    (hx : ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ,
      ‖X - (Hilbert.sample q hq).localize (box n) X‖ ≤ C*exp (-(d*(n+1:ℕ))))
    (hv : ∃ B : ℝ, ∀ n, ‖V n‖ ≤ B)
    (ht : Tendsto (fun n => u^n * ⟪X,V n⟫) atTop (𝓝 a)) :
    Tendsto (fun n => u^n * ⟪(Hilbert.sample q hq).localize (box (n^2)) X,V n⟫)
      atTop (𝓝 a) := by
  obtain ⟨d,hd,C,hC,he⟩ := hx
  obtain ⟨B,hB⟩ := hv
  have hh := (square hu hd).mul_const (C*B)
  rw [zero_mul] at hh
  refine ht.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hh)
  refine .of_forall fun n => ?_
  rw [Real.dist_eq,← mul_sub,← inner_sub_left,abs_mul,abs_of_pos (pow_pos hu n)]
  refine (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (he (n^2)) (hB n) (norm_nonneg _) (by positivity))) (pow_pos hu _).le).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
