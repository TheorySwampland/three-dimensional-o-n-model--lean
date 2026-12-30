module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Every
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Operator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A family of layers with small high moments is split into bounded
centered layers and a rest. The rest gains any wanted power of the ratio
between the size of the layers and the level of the cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open Meet.Reading (Hilbert)
open Real (exp)
open Feedback
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical ENNReal

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B] {p : Letters B}
    {β : Group3 →* Equiv.Perm B} {r : ℕ}

/-- A number cut at the level `Y`. -/
def cut (Y x : ℝ) : ℝ := max (-Y) (min Y x)

theorem cut_bound {Y : ℝ} (hY : 0 ≤ Y) (x : ℝ) : |cut Y x| ≤ Y :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hY]) (min_le_left _ _)⟩

theorem cut_error {Y : ℝ} (hY : 0 < Y) (x : ℝ) (N : ℕ) : |x-cut Y x| ≤ |x|^(N+1)/Y^N := by
  by_cases h : |x| ≤ Y
  · have h₁ := abs_le.mp h
    rw [cut,min_eq_right h₁.2,max_eq_right h₁.1,sub_self,abs_zero]
    positivity
  · have h₁ := (not_le.mp h).le
    have h₂ : |x-cut Y x| ≤ |x| := by
      unfold cut
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx] at h₁ ⊢
        rw [min_eq_left h₁,max_eq_right (by linarith only [hY]),abs_of_nonneg (sub_nonneg.mpr h₁)]
        linarith only [hY]
      · rw [abs_of_nonpos hx] at h₁ ⊢
        rw [min_eq_right (by linarith only [hx,hY]),max_eq_left (by linarith only [h₁]),
          abs_of_nonpos (by linarith only [h₁])]
        linarith only [hY]
    rw [le_div_iff₀ (pow_pos hY N),pow_succ']
    exact mul_le_mul h₂ (pow_le_pow_left₀ hY.le h₁ N) (pow_nonneg hY.le _) (abs_nonneg _)

/-- The mean of a word function. -/
def wordMean (p : Letters B) (r : ℕ) (f : Word B r → ℝ) : ℝ := ∫ w, f ((box r).restrict w) ∂p.toMeasure

/-- The bounded centered part of one layer. -/
def bounded (p : Letters B) (Y : ℝ) (f : Word B r → ℝ) (y : Word B r) : ℝ :=
  cut Y (f y)-wordMean p r fun y => cut Y (f y)

theorem word_function_integrable (p : Letters B) (f : Word B r → ℝ) :
    Integrable (fun w => f ((box r).restrict w)) p.toMeasure := by
  refine (integrable_const (∑ y, |f y|)).mono' ((measurable_of_countable f).comp
    (measurable_restrict _)).aestronglyMeasurable (.of_forall fun w => ?_)
  exact single_le_sum (f := fun y => |f y|) (fun _ _ => abs_nonneg _) (mem_univ _)

theorem bounded_bound {Y : ℝ} (hY : 0 ≤ Y) (f : Word B r → ℝ) (y : Word B r) :
    |bounded p Y f y| ≤ 2*Y := by
  have h : |wordMean p r fun y => cut Y (f y)| ≤ Y := by
    refine abs_integral_le_integral_abs.trans ((integral_mono
      (word_function_integrable p fun y => cut Y (f y)).abs (integrable_const Y)
        fun w => cut_bound hY _).trans_eq ?_)
    rw [integral_const,probReal_univ,one_smul]
  exact (abs_sub _ _).trans ((add_le_add (cut_bound hY _) h).trans_eq (two_mul Y).symm)

theorem bounded_mean (Y : ℝ) (f : Word B r → ℝ) : wordMean p r (bounded p Y f) = 0 := by
  unfold wordMean bounded
  rw [integral_sub (word_function_integrable p fun y => cut Y (f y)) (integrable_const _),
    integral_const,probReal_univ,one_smul]
  exact sub_self _

omit [Fintype B] [MeasurableSingletonClass B] in
theorem bounded_carry (Y : ℝ) {f : Word B r → ℝ} (g : Group3) (hf : ∀ y, f (carryWord β g r y) = f y)
    (y : Word B r) : bounded p Y f (carryWord β g r y) = bounded p Y f y := by
  unfold bounded
  rw [hf]

theorem expand_power (f : Word B r → ℝ) {k : ℕ} (hk : 0 < k) :
    lpNorm ((Hilbert.tests p).expand (box r) f) k p.toMeasure^k =
      ∫ w, |f ((box r).restrict w)|^k ∂p.toMeasure := by
  rw [lpNorm_power (Lp.aestronglyMeasurable _) hk]
  refine integral_congr_ae ?_
  filter_upwards [Meet.Terminal.evaluate_word p (box r) f] with w hw
  rw [hw]
  rfl

/-- The cut costs a high power of the ratio. -/
theorem cut_moment {Y : ℝ} (hY : 0 < Y) (f : Word B r → ℝ) {k : ℕ} (hk : 0 < k) (N : ℕ) :
    lpNorm ((Hilbert.tests p).expand (box r) fun y => f y-cut Y (f y)) k p.toMeasure ≤
      lpNorm ((Hilbert.tests p).expand (box r) f) ((N+1)*k:ℕ) p.toMeasure^(N+1)/Y^N := by
  have hn : 0 ≤ lpNorm ((Hilbert.tests p).expand (box r) f) ((N+1)*k:ℕ) p.toMeasure := lpNorm_nonneg
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) hk.ne').mp ?_
  rw [expand_power _ hk,div_pow,← pow_mul,expand_power _ (Nat.mul_pos (Nat.succ_pos N) hk),
    ← pow_mul,← integral_div]
  refine integral_mono (word_function_integrable p fun y => |f y-cut Y (f y)|^k)
    ((word_function_integrable p fun y => |f y|^((N+1)*k)).div_const _) fun w => ?_
  refine (pow_le_pow_left₀ (abs_nonneg _) (cut_error hY _ N) k).trans_eq ?_
  rw [div_pow,← pow_mul,← pow_mul]

theorem mean_moment (f : Word B r → ℝ) {k : ℕ} (hk : 0 < k) :
    |wordMean p r f| ≤ lpNorm ((Hilbert.tests p).expand (box r) f) k p.toMeasure := by
  have h₁ : |wordMean p r f| ≤ lpNorm ((Hilbert.tests p).expand (box r) f) (1:ℕ) p.toMeasure := by
    have h₂ := expand_power (p := p) f (k := 1) one_pos
    rw [pow_one] at h₂
    rw [h₂]
    simp only [pow_one]
    exact abs_integral_le_integral_abs
  refine h₁.trans ?_
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (Transport.expand_memLp p (box r) f k).ne
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast hk))

/-- The rest of one centered layer. -/
theorem rest_moment {Y : ℝ} (hY : 0 < Y) {f : Word B r → ℝ} (hf : wordMean p r f = 0) {k : ℕ}
    (hk : 0 < k) (N : ℕ) :
    lpNorm ((Hilbert.tests p).expand (box r) fun y => f y-bounded p Y f y) k p.toMeasure ≤
      2*(lpNorm ((Hilbert.tests p).expand (box r) f) ((N+1)*k:ℕ) p.toMeasure^(N+1)/Y^N) := by
  let u (y : Word B r) := f y-cut Y (f y)
  have hu := cut_moment (p := p) hY f hk N
  have hmean : wordMean p r (fun y => cut Y (f y)) = -wordMean p r u := by
    have h₁ : wordMean p r u = wordMean p r f-wordMean p r fun y => cut Y (f y) :=
      integral_sub (word_function_integrable p f) (word_function_integrable p fun y => cut Y (f y))
    rw [h₁,hf]
    ring
  have he : (fun y => f y-bounded p Y f y) = u+fun _ => -wordMean p r u := by
    funext y
    unfold bounded
    rw [hmean]
    change f y-(cut Y (f y)- -wordMean p r u) = f y-cut Y (f y)+-wordMean p r u
    ring
  have hconst : lpNorm ((Hilbert.tests p).expand (box r) fun _ => -wordMean p r u) k p.toMeasure ≤
      |wordMean p r u| := by
    refine (pow_le_pow_iff_left₀ lpNorm_nonneg (abs_nonneg _) hk.ne').mp ?_
    rw [expand_power _ hk]
    simp only [abs_neg]
    rw [integral_const,probReal_univ,one_smul]
  have hadd : lpNorm ((Hilbert.tests p).expand (box r) fun y => f y-bounded p Y f y) k p.toMeasure ≤
      lpNorm ((Hilbert.tests p).expand (box r) u) k p.toMeasure+
        lpNorm ((Hilbert.tests p).expand (box r) fun _ => -wordMean p r u) k p.toMeasure := by
    have h₁ : ((Hilbert.tests p).expand (box r) fun y => f y-bounded p Y f y : Hilbert p) =
        (Hilbert.tests p).expand (box r) u+(Hilbert.tests p).expand (box r) fun _ => -wordMean p r u := by
      rw [he,← Meet.Correction.expand_apply,map_add,Meet.Correction.expand_apply,
        Meet.Correction.expand_apply]
    rw [h₁,← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_add _ _),toReal_eLpNorm]
    exact lpNorm_add_le (Transport.expand_memLp p (box r) u k) (by exact_mod_cast hk)
  have h₂ := mean_moment (p := p) u hk
  linarith only [hadd,hconst,h₂,hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
