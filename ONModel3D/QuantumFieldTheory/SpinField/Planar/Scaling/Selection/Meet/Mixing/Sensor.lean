module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Ball.Pair
import Mathlib.Tactic.Positivity

/-! Conditional averaging of finite word tests through a private
sensor. A maximal correlation bound on its two magnetic records
passes to the actual letter table by conditional independence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing

open MeasureTheory ProbabilityTheory Reference UniqueCFT.Report Finset
open scoped Classical

namespace Private

variable {A Ω : Type} [Fintype A] [MeasurableSpace Ω] (U : Sensor Ω A)
    (μ : ProbabilityMeasure Ω) (V : Finset Site)

def array (ω : Ω) := Law.array fun i : ↥V => U.read ω i.val

def observe (f : (↥V → A) → ℝ) (ω : Ω) := (array U V ω).mean f

theorem measurable (x : ↥V → A) : Measurable fun ω => (array U V ω).mass x :=
  Finset.measurable_prod _ fun i _ => U.measurable i.val (x i)

/-- Only the sampling kernels of letters actually read by f need
to be measurable in the indicated sub-sigma-algebra. -/
theorem local_read (R : Ω → Site → Law A) (ω₀ : Ω)
    {J : Finset (↥V)}
    {f : (↥V → A) → ℝ} (hf : Reads J f)
    (hm : ∀ i ∈ J, ∀ x, Measurable fun ω => (R ω i.val).mass x) :
    Measurable (fun ω => (Law.array fun i : ↥V => R ω i.val).mean f) := by
  let L (ω : Ω) (i : ↥V) := if i ∈ J then R ω i.val else R ω₀ i.val
  have he : (fun ω => (Law.array fun i : ↥V => R ω i.val).mean f) =
      fun ω => (Law.array (L ω)).mean f := by
    funext ω
    exact Law.array_local (p := fun i : ↥V => R ω i.val) (q := L ω) hf
      fun i hi => (ite_eq_left hi).symm
  rw [he]
  refine Finset.measurable_sum _ fun x _ => Measurable.mul ?_ measurable_const
  change Measurable fun ω : Ω => ∏ i : ↥V, (L ω i).mass (x i)
  apply Finset.measurable_prod
  intro i _
  by_cases hi : i ∈ J
  · simp only [L,ite_eq_left hi]
    exact hm i hi _
  simp only [L,ite_eq_right hi]
  exact measurable_const

theorem memLp (f : (↥V → A) → ℝ) : MemLp (observe U V f) 2 μ.toMeasure := by
  have hm : Measurable (observe U V f) :=
    Finset.measurable_sum _ fun x _ => (measurable U V x).mul measurable_const
  refine MemLp.of_bound hm.aestronglyMeasurable ‖f‖ (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (array U V ω).abs_mean_bound fun x => (Real.norm_eq_abs _).symm.le.trans
    (norm_le_pi_norm f x)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem integral (f : (↥V → A) → ℝ) :
    ∫ ω, observe U V f ω ∂μ.toMeasure = mean (U.draw μ) V f := by
  have hi (x : ↥V → A) : Integrable (fun ω => (array U V ω).mass x) μ.toMeasure := by
    refine (integrable_const (μ := μ.toMeasure) (1 : ℝ)).mono'
      (measurable U V x).aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg ((array U V ω).positive x).le]
    exact (array U V ω).le_one x
  unfold observe Law.mean mean
  rw [integral_finsetSum _ (fun x _ => (hi x).mul_const (f x))]
  refine sum_congr rfl fun x _ => ?_
  rw [integral_mul_const,Sensor.draw_entries]
  rfl

theorem square (f : (↥V → A) → ℝ) :
    (∫ ω, observe U V f ω ^ 2 ∂μ.toMeasure) ≤ mean (U.draw μ) V (fun x => f x ^ 2) := by
  rw [← integral]
  refine integral_mono ((memLp U μ V f).integrable_sq)
    ((memLp U μ V _).integrable (by norm_num)) fun ω => ?_
  exact (sq_abs _).symm.le.trans ((pow_le_pow_left₀ (abs_nonneg _)
    ((array U V ω).abs_mean_le f) 2).trans (Erase.jensen _ _))

theorem cross {J W : Finset (↥V)} {f g : (↥V → A) → ℝ} {c : ℝ}
    (hf : Reads J f) (hg : Reads W g) (hd : Disjoint J W) (hc : 0 ≤ c)
    (h : Recovery.Smooth.Exterior.Ball.Cross μ.toMeasure (observe U V f) (observe U V g) c) :
    Mixing.Cross (U.draw μ) V f g c := by
  have he : observe U V f * observe U V g = observe U V (fun x => f x * g x) :=
    funext fun ω => (Law.array_disjoint hf hg hd (fun i : ↥V => U.read ω i.val)).symm
  rw [Recovery.Smooth.Exterior.Ball.Cross,covariance_eq_sub (memLp U μ V f) (memLp U μ V g),
    he,integral,integral,integral] at h
  rw [Mixing.Cross,second,second,mul_assoc,← Real.sqrt_mul (mean_nonneg _ _)]
  exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul
    (square U μ V f) (square U μ V g) (integral_nonneg fun _ => sq_nonneg _)
    (mean_nonneg _ _))) hc)

end Private

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing
