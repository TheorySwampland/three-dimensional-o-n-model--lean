module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Split
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Attach

/-! Ordered cuts of one arm, reconnect/transverse.md and summable/duration.md (3).
Multiplication by the elapsed weighted time commutes with a chain up to one more
cut of that chain. Hence the `n`-th power of the weighted time of one arm is
`n !` times the sum over `n` cuts in their order along the arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut

open MeasureTheory
open scoped ENNReal NNReal
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks (lag lag_add measurable_lag)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Bridge.Graph I E)
  {q r : I → ℝ} {F : Reading I}

/-- The arm from `f` to `h` with `n` cuts at sites weighted by `a`. -/
def cuts (a : I → ℝ≥0) (h : I → ℝ) (F : Reading I) : ℕ → (I → ℝ) → Reading I
  | 0, f => act (mix g f h) F
  | n+1, f => fun q => ∑ x, (a x : ℝ≥0∞) *
      act (mix g (Pi.single x 1) f) (cuts a h F n (Pi.single x 1)) q

/-- The elapsed time weighted by `a`, from the radii `q`. -/
def elapsed (a : I → ℝ≥0) (q : I → ℝ) : Reading I := lag (fun x => (a x : ℝ≥0∞)) q

omit [DecidableEq I] in
theorem measurable_elapsed (a : I → ℝ≥0) (q : I → ℝ) : Measurable (elapsed a q) :=
  measurable_lag _ _

omit [DecidableEq I] in
theorem elapsed_ne_top (a : I → ℝ≥0) (q r : I → ℝ) : elapsed a q r ≠ ⊤ :=
  ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top

omit [DecidableEq I] in
@[simp] theorem elapsed_self (a : I → ℝ≥0) (q : I → ℝ) : elapsed a q q = 0 := by
  simp [elapsed, lag]

theorem measurable_cuts (a : I → ℝ≥0) (h : I → ℝ) (hF : Measurable F) (n : ℕ) (f : I → ℝ) :
    Measurable (cuts g a h F n f) := by
  induction n generalizing f with
  | zero => exact measurable_act _ hF
  | succ n ih =>
    exact Finset.measurable_fun_sum _ fun x _ => (measurable_act _ (ih _)).const_mul _

/-- One mark of the weighted time cuts the arm once. -/
theorem mark (a : I → ℝ≥0) (f h : I → ℝ) (hF : Measurable F) (q : I → ℝ) :
    act (mix g f h) (fun r => elapsed a q r * F r) q =
      ∑ x, (a x : ℝ≥0∞) * act (mix g (Pi.single x 1) f) (act (mix g (Pi.single x 1) h) F) q := by
  have hs (r : I → ℝ) : elapsed a q r * F r =
      ∑ x, (a x : ℝ≥0∞) * spend x (q x) F r := by
    simp only [elapsed, lag, Finset.sum_mul, spend, mul_assoc]
  simp only [hs]
  rw [Marks.act_sum _ Finset.univ (f := fun x r => (a x : ℝ≥0∞) * spend x (q x) F r)
    fun x _ => (measurable_spend x _ hF).const_mul _]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [act_scale _ (measurable_spend x _ hF), Signed.two_legs_mix g f h x hF]
  rfl

theorem elapsed_act (a : I → ℝ≥0) (b : Kernel I) (hF : Measurable F) (hr : 0 ≤ r) (hq : r ≤ q) :
    act b (fun s => elapsed a q s * F s) r =
      elapsed a q r * act b F r + act b (fun s => elapsed a r s * F s) r := by
  rw [← act_scale b hF, ← act_add b (hF.const_mul _)]
  refine Marks.congr b hr fun s _ hs => ?_
  rw [elapsed, lag_add _ hq hs, add_mul]
  rfl

/-- The commutator of the weighted time with an arm of `n` cuts. -/
theorem cuts_elapsed (a : I → ℝ≥0) (h : I → ℝ) (hF : Measurable F) (n : ℕ) (f : I → ℝ)
    (hr : 0 ≤ r) (hq : r ≤ q) :
    cuts g a h (fun s => elapsed a q s * F s) n f r =
      elapsed a q r * cuts g a h F n f r + (n + 1 : ℕ) * cuts g a h F (n + 1) f r := by
  induction n generalizing f r with
  | zero =>
    rw [cuts, elapsed_act a _ hF hr hq, mark g a f h hF]
    simp [cuts]
  | succ n ih =>
    have hm (k : ℕ) (x : I) := measurable_cuts g a h hF k (Pi.single x 1)
    have hx (x : I) : act (mix g (Pi.single x 1) f)
        (cuts g a h (fun s => elapsed a q s * F s) n (Pi.single x 1)) r =
        elapsed a q r * act (mix g (Pi.single x 1) f) (cuts g a h F n (Pi.single x 1)) r +
        (∑ y, (a y : ℝ≥0∞) * act (mix g (Pi.single y 1) f) (act (mix g (Pi.single x 1)
          (Pi.single y 1)) (cuts g a h F n (Pi.single x 1))) r) +
        (n + 1 : ℕ) * act (mix g (Pi.single x 1) f) (cuts g a h F (n + 1) (Pi.single x 1)) r := by
      rw [Marks.congr _ hr fun s hs hu => ih (Pi.single x 1) hs (hu.trans hq),
        act_add (F := fun s => elapsed a q s * cuts g a h F n (Pi.single x 1) s) _
          ((measurable_elapsed a q).mul (hm n x))
          (fun s => ((n + 1 : ℕ) : ℝ≥0∞) * cuts g a h F (n + 1) (Pi.single x 1) s),
        act_scale _ (hm (n + 1) x),
        elapsed_act a _ (hm n x) hr hq, mark g a _ _ (hm n x)]
      refine congrArg (_ + · + _) (Finset.sum_congr rfl fun y _ => ?_)
      rw [Site.mix_flip g (Pi.single y 1) (Pi.single x 1) (measurable_act _ (hm n x)),
        act_comm _ _ (hm n x)]
    have hs : (∑ x, (a x : ℝ≥0∞) * ∑ y, (a y : ℝ≥0∞) * act (mix g (Pi.single y 1) f)
        (act (mix g (Pi.single x 1) (Pi.single y 1)) (cuts g a h F n (Pi.single x 1))) r) =
        cuts g a h F (n + 2) f r := by
      simp only [cuts, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Marks.act_sum _ Finset.univ (f := fun x s => (a x : ℝ≥0∞) * act (mix g (Pi.single x 1)
        (Pi.single y 1)) (cuts g a h F n (Pi.single x 1)) s)
        fun x _ => (measurable_act _ (hm n x)).const_mul _, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [act_scale _ (measurable_act _ (hm n x)), mul_left_comm]
    calc
      _ = ∑ x, (a x : ℝ≥0∞) * act (mix g (Pi.single x 1) f)
          (cuts g a h (fun s => elapsed a q s * F s) n (Pi.single x 1)) r := rfl
      _ = elapsed a q r * cuts g a h F (n + 1) f r + cuts g a h F (n + 2) f r +
          (n + 1 : ℕ) * cuts g a h F (n + 2) f r := by
        simp only [hx, mul_add, Finset.sum_add_distrib, hs]
        simp only [cuts, Finset.mul_sum, mul_left_comm]
      _ = _ := by push_cast; ring

/-- The powers of the weighted time of one arm, by the number of cuts. -/
theorem cuts_power (a : I → ℝ≥0) (h : I → ℝ) (hF : Measurable F) (n m : ℕ) (f : I → ℝ)
    (hq : 0 ≤ q) :
    (m.factorial : ℝ≥0∞) * cuts g a h (fun s => elapsed a q s ^ n * F s) m f q =
      ((m + n).factorial : ℝ≥0∞) * cuts g a h F (m + n) f q := by
  induction n generalizing m with
  | zero => simp
  | succ n ih =>
    have hs : (fun s => elapsed a q s ^ (n + 1) * F s) =
        fun s => elapsed a q s * (elapsed a q s ^ n * F s) := by
      funext s; rw [pow_succ', mul_assoc]
    have hm : Measurable fun s => elapsed a q s ^ n * F s :=
      ((measurable_elapsed a q).pow_const n).mul hF
    rw [hs, cuts_elapsed g a h hm m f hq le_rfl, elapsed_self, zero_mul, zero_add, ← mul_assoc,
      ← Nat.cast_mul, mul_comm m.factorial, ← Nat.factorial_succ, ih (m + 1),
      show m + 1 + n = m + (n + 1) by omega]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Cut
end
