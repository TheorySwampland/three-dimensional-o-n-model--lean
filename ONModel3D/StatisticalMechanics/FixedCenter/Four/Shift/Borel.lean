module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Combine

/-! Borel dependence of the test on arbitrary measurable exterior data,
including choices of signs using all the observed radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open PhaseDiagram Leaf MeasureTheory

variable {V E I Ω : Type} [MeasurableSpace Ω]

theorem measurable_strength {α T : Ω → Side E → ℝ} {s : Ω → ℝ}
    (ha : Measurable α) (hs : Measurable s) (hT : Measurable T) :
    Measurable fun z => strength (α z) (s z) (T z) := by
  refine Measurable.of_eval fun e => ?_
  unfold strength
  split
  · exact ((measurable_pi_apply _).comp ha).mul ((measurable_pi_apply _).comp hT)
  · exact ((measurable_pi_apply _).comp hT).div hs

variable [Fintype E]

theorem measurable_angle [Fintype I] (q : E → XY.Charge I) {A : Ω → E → ℝ} (ha : Measurable A)
    {x : Ω → I → Circle} (hx : Measurable x) :
    Measurable fun z => XY.angleWeight q (A z) 1 (x z) := by
  simp only [XY.angleWeight, Pi.one_apply, mul_one]
  exact (Finset.measurable_fun_sum _ fun e _ => ((measurable_pi_apply e).comp ha).mul
    ((XY.continuous_re.comp (map_continuous (q e))).measurable.comp hx)).exp

theorem measurable_M [Fintype I] (q : E → XY.Charge I) (e : E) :
    Measurable fun A => M q A e := by
  have hw : Measurable fun z : (E → ℝ) × (I → Circle) => XY.angleWeight q z.1 1 z.2 :=
    measurable_angle _ measurable_fst measurable_snd
  have hr : Measurable fun z : (E → ℝ) × (I → Circle) => XY.re (q e z.2) :=
    (XY.continuous_re.comp (map_continuous (q e))).measurable.comp measurable_snd
  unfold M XY.fourier XY.coefficient XY.partition
  exact (measurable_pi_apply _).mul
    ((hr.mul hw).stronglyMeasurable.integral_prod_right'.measurable.div
      hw.stronglyMeasurable.integral_prod_right'.measurable)

variable {α T l : Ω → Side E → ℝ} {s y : Ω → ℝ} {x : Ω → Vertex V E → Circle}

theorem measurable_base [Fintype V] (u v : E → V) (ha : Measurable α) (hs : Measurable s)
    (hT : Measurable T) (hx : Measurable x) :
    Measurable fun z => base u v (α z) (s z) (T z) (x z) := by
  unfold base logRadial
  refine Measurable.mul ?_ (measurable_angle _ (measurable_strength ha hs hT) hx)
  refine Measurable.exp (Finset.measurable_fun_sum _ fun i _ => ?_)
  fun_prop

variable [Fintype V]

theorem measurable_density (u v : E → V) (ha : Measurable α) (hs : Measurable s)
    (hT : Measurable T) : Measurable fun z => density u v (α z) 0 (s z) (T z) := by
  have hg : Measurable fun w : Ω × (Vertex V E → Circle) =>
      base u v (α w.1) (s w.1) (T w.1) w.2 :=
    measurable_base _ _ (ha.comp measurable_fst) (hs.comp measurable_fst)
      (hT.comp measurable_fst) measurable_snd
  simp only [← integral_base]
  exact hg.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_moved (u v : E → V) (α : Side E → ℝ) (s z : ℝ) :
    Measurable (moved u v α s z) :=
  measurable_const.mul (measurable_density _ _ measurable_const measurable_const
    (by fun_prop))

variable [DecidableEq V] [DecidableEq E]

theorem measurable_signal (u v : E → V) (b : Bool) (i : Side E) (ha : Measurable α)
    (hs : Measurable s) (hT : Measurable T) (hx : Measurable x) :
    Measurable fun z => signal u v (α z) (s z) (T z) b (x z) i := by
  simp only [signal_eq]
  have h := measurable_strength ha hs hT
  exact (((measurable_pi_apply _).comp h).mul
    ((XY.continuous_re.comp (map_continuous (charge u v (i,b)))).measurable.comp hx)).sub
      ((measurable_M _ _).comp h)

theorem measurable_probe (u v : E → V) (b : Bool) (ha : Measurable α) (hs : Measurable s)
    (hy : Measurable y) (hl : Measurable l) (hT : Measurable T) (hx : Measurable x) :
    Measurable fun z => probe u v (α z) (s z) (y z) b (l z) (T z) (x z) := by
  unfold probe
  refine (Measurable.sub (hy.mul (Finset.measurable_fun_sum _ fun i _ =>
    ((measurable_pi_apply _).comp hl).mul (measurable_signal _ _ _ i ha hs hT hx))) ?_).div_const _
  unfold expense
  fun_prop

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
