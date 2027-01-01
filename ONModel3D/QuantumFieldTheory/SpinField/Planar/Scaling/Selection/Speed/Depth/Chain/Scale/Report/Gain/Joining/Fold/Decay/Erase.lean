module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Rate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Control the common terminal centering on every subinterval.
The initial mean in the contraction theorem can be removed before
centering at the endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference
open Meet.Reading (positive)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp)
open Reverse (Test along along_succ along_lift normAt normAt_nonneg normAt_mono normAt_sub)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m M t i j k r n : ℕ} {K : Channel (width m) A} {κ : ℝ} {q : ℕ → Letters A}
    {a b c B C D U : ℝ}

open NonGaussian
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ} {L₀ : ℕ}

variable [Nonempty A]

theorem Rate.segment (h : Rate ν η L₀ r C c) (hC : 1 ≤ C) (hr : 2 ≤ r)
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
    (ho : (0:Site) ∉ K.cell) (hm : 0 < m) (he : ε ≤ η)
    (hv : ∀ j < n, Temporal.Realized ν hc (q j) ε L₀ (n-j))
    (hs : ∀ j < n, K.push (q j) = q (j+1)) (hn : n ≤ M) (hM : 4 ≤ M)
    (ht : t ≤ n) :
    Segment q (Reverse.predict hc hκ hq M) t r (2*C) c (erase (q t) M) := by
  intro j hj f
  have hp := positive (hq t) hκ
  have hr' : 1 ≤ r := by omega
  have h₀ := zero_lt_one.trans_le hC
  rcases hj.eq_or_lt with hj|hj
  · subst j
    rw [tsub_self,along,LinearMap.id_apply,sub_self,mul_zero,neg_zero,Real.exp_zero,mul_one]
    refine (erase_bound hp hr' f).trans ?_
    exact mul_le_mul (by linarith only [hC,mul_nonneg h₀.le (Nat.cast_nonneg (α := ℝ) M)] :
      2 ≤ 2*C*(1+(M:ℝ))) (normAt_mono _ (by omega) _) (normAt_nonneg ..) (by positivity)
  have hh := h hc hκ (q := fun i => q (j+i)) (fun i => hq (j+i)) ho hm he
    (hv j (by omega)) (fun i hi => hs (j+i) (by omega))
    (show t-j ≤ n-j by omega) (by omega) hM f
  simp only [Nat.add_sub_of_le hj.le,Nat.add_zero,Nat.cast_sub hj.le] at hh
  have heq : erase (q t) M (along (Reverse.predict hc hκ hq M) j (t-j) f) =
      erase (q t) M (Reverse.centered hc hκ (q := fun i => q (j+i))
        (fun i => hq (j+i)) le_rfl (t-j) f) := by
    rw [Reverse.centered,LinearMap.sub_apply,map_sub,erase_const hp,sub_zero]
    exact congrArg (erase (q t) M) (along_lift hc hκ hq j le_rfl f (t-j))
  rw [heq]
  exact (erase_bound hp hr' _).trans
    ((mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
