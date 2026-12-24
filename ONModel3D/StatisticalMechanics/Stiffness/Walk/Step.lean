module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Shade
import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod

/-! One stay of the path and the following jump as kernels on sites and
environments. The angle at the current site grows until the end of the
quadrant, weighted by the ratio of the partition functions of the first colour,
continuity/road.md section 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory ProbabilityTheory
open Color
open Mark (Axes)
open Directional (adjacent)
open scoped ENNReal

variable {N : ℕ+} {β : ℝ} {x : Site}

/-- A site and an environment. -/
abbrev State (N : ℕ+) : Type := Site × SpinConfiguration N

theorem measurable_state {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {f : Site × X → Y}
    (h : ∀ x, Measurable fun z => f (x, z)) : Measurable f :=
  measurable_from_prod_countable_right h

/-- The weight of a stay in which the angle at x grows by θ. -/
def density (β : ℝ) (E : Axes N) (x : Site) (θ : ℝ) (η : SpinConfiguration N) : ℝ≥0∞ :=
  (ahead E x θ).indicator (fun η => ENNReal.ofReal
    (tilt β (amplitude E.p η) x
      (amplitude E.p η x * Real.cos θ - amplitude E.q η x * Real.sin θ) /
        magnet β 0 (amplitude E.p η) x)) η

theorem density_ne_top (β : ℝ) (E : Axes N) (x : Site) (θ : ℝ) (η : SpinConfiguration N) :
    density β E x θ η ≠ ∞ := by
  classical
  rw [density, Set.indicator_apply]
  split_ifs
  exacts [ENNReal.ofReal_ne_top, ENNReal.zero_ne_top]

/-- The rate of a jump from x to y in the environment at the end of a stay. -/
def toss (β : ℝ) (E : Axes N) (x y : Site) (η : SpinConfiguration N) : ℝ≥0∞ :=
  ENNReal.ofReal (β * (amplitude E.q η x * height β 0 (amplitude E.p η) y))

theorem measurable_magnet' (hβ : 0 ≤ β) (u : Spin N) (x : Site) :
    Measurable fun η : SpinConfiguration N => magnet β 0 (amplitude u.val η) x :=
  measurable_magnet hβ 0 u x

theorem measurable_toss (hβ : 0 ≤ β) (E : Axes N) (x y : Site) : Measurable (toss β E x y) :=
  (((measurable_height_abs E.q x).mul (measurable_height hβ 0 (Local.axisP E) y)).const_mul
    β).ennreal_ofReal

theorem measurable_density (hβ : 0 ≤ β) (E : Axes N) (x : Site) :
    Measurable fun p : ℝ × SpinConfiguration N => density β E x p.1 p.2 := by
  have hp : Measurable fun p : ℝ × SpinConfiguration N => amplitude E.p p.2 x :=
    (measurable_height_abs E.p x).comp measurable_snd
  have hq : Measurable fun p : ℝ × SpinConfiguration N => amplitude E.q p.2 x :=
    (measurable_height_abs E.q x).comp measurable_snd
  have hc : Measurable fun p : ℝ × SpinConfiguration N => Real.cos p.1 :=
    Real.measurable_cos.comp measurable_fst
  have hs : Measurable fun p : ℝ × SpinConfiguration N => Real.sin p.1 :=
    Real.measurable_sin.comp measurable_fst
  have hm : Measurable fun p : ℝ × SpinConfiguration N => magnet β 0 (amplitude E.p p.2) x :=
    (measurable_magnet' hβ (Local.axisP E) x).comp measurable_snd
  have ht := measurable_tilt hβ (Local.axisP E) x (measurable_snd (α := ℝ) (β := SpinConfiguration N))
    ((hp.mul hc).sub (hq.mul hs))
  have hset : MeasurableSet {p : ℝ × SpinConfiguration N | p.2 ∈ ahead E x p.1} :=
    (measurableSet_lt measurable_const hp).inter ((measurableSet_lt measurable_const hq).inter
      (measurableSet_lt measurable_const ((hp.mul hc).sub (hq.mul hs))))
  have h := (ht.div hm).ennreal_ofReal.indicator hset
  exact h

/-- The angles which can be added at one site. -/
def quarter : Measure ℝ := volume.restrict (Set.Ioo 0 (Real.pi / 2))

instance : IsFiniteMeasure quarter := by unfold quarter; infer_instance

/-- One stay at the current site. -/
def hold (β : ℝ) (E : Axes N) : Kernel (State N) (State N) :=
  (Kernel.id ×ₖ (Kernel.const (State N) quarter).withDensity
    fun z θ => density β E z.1 θ z.2).map fun p => (p.1.1, swirlAt E p.1.1 p.2 (cover E p.1.2))

theorem measurable_regroup {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] : Measurable fun p : (X × Y) × Z => (p.1.1, p.1.2, p.2) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

theorem measurable_hold_density (hβ : 0 ≤ β) (E : Axes N) :
    Measurable (Function.uncurry fun (z : State N) θ => density β E z.1 θ z.2) := by
  have h : Measurable fun p : Site × (SpinConfiguration N × ℝ) => density β E p.1 p.2.2 p.2.1 := by
    refine measurable_state fun x => ?_
    have h1 : Measurable fun p : SpinConfiguration N × ℝ => (p.2, p.1) :=
      measurable_snd.prodMk measurable_fst
    have h2 := (measurable_density hβ E x).comp h1
    exact h2
  have h1 := h.comp measurable_regroup
  exact h1

theorem measurable_move (E : Axes N) (x : Site) : Measurable
    fun p : ℝ × SpinConfiguration N => swirlAt E x p.1 (cover E p.2) := by
  have h1 : Measurable fun p : ℝ × SpinConfiguration N => (p.1, cover E p.2) :=
    measurable_fst.prodMk ((continuous_cover E).measurable.comp measurable_snd)
  have h2 := (continuous_swirlAt E x).measurable.comp h1
  exact h2

theorem measurable_hold_end (E : Axes N) : Measurable
    fun p : State N × ℝ => ((p.1.1, swirlAt E p.1.1 p.2 (cover E p.1.2)) : State N) := by
  have h : Measurable fun p : Site × (SpinConfiguration N × ℝ) =>
      ((p.1, swirlAt E p.1 p.2.2 (cover E p.2.1)) : State N) := by
    refine measurable_state fun x => ?_
    have h1 : Measurable fun p : SpinConfiguration N × ℝ => (p.2, p.1) :=
      measurable_snd.prodMk measurable_fst
    have h2 := (measurable_move E x).comp h1
    exact measurable_const.prodMk h2
  have h1 := h.comp measurable_regroup
  exact h1

instance (β : ℝ) (E : Axes N) : IsSFiniteKernel (hold β E) := by
  unfold hold
  have : IsSFiniteKernel ((Kernel.const (State N) quarter).withDensity
      fun z θ => density β E z.1 θ z.2) := Kernel.IsSFiniteKernel.withDensity _ fun z θ => by
    exact density_ne_top β E _ θ _
  infer_instance

theorem lintegral_hold (hβ : 0 ≤ β) (E : Axes N) (z : State N) {F : State N → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ w, F w ∂hold β E z =
      ∫⁻ θ in Set.Ioo 0 (Real.pi / 2),
        density β E z.1 θ z.2 * F (z.1, swirlAt E z.1 θ (cover E z.2)) := by
  have hm := hF.comp (measurable_hold_end E)
  have : IsSFiniteKernel ((Kernel.const (State N) quarter).withDensity
      fun z θ => density β E z.1 θ z.2) := Kernel.IsSFiniteKernel.withDensity _ fun z θ => by
    exact density_ne_top β E _ θ _
  rw [hold, Kernel.lintegral_map _ (measurable_hold_end E) _ hF]
  exact (Kernel.lintegral_id_prod hm _ z).trans
    (Kernel.lintegral_withDensity _ (measurable_hold_density hβ E) z
      (hm.comp measurable_prodMk_left))

/-- The jump to one of the neighbours. -/
def jump (hβ : 0 ≤ β) (E : Axes N) : Kernel (State N) (State N) where
  toFun z := ∑ y ∈ adjacent z.1, toss β E z.1 y z.2 • Measure.dirac (y, z.2)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs => measurable_state fun x => ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.measurable_fun_sum _ fun y _ => (measurable_toss hβ E x y).mul ?_
    simp only [Measure.dirac_apply' _ hs]
    exact (measurable_const.indicator hs).comp (measurable_const.prodMk measurable_id)

theorem lintegral_jump (hβ : 0 ≤ β) (E : Axes N) (z : State N) {F : State N → ℝ≥0∞}
    (hF : Measurable F) : ∫⁻ w, F w ∂jump hβ E z =
      ∑ y ∈ adjacent z.1, toss β E z.1 y z.2 * F (y, z.2) := by
  change ∫⁻ w, F w ∂(∑ y ∈ adjacent z.1, toss β E z.1 y z.2 • Measure.dirac (y, z.2)) = _
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hF, smul_eq_mul]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
