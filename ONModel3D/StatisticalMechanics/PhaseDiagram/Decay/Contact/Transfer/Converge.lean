module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Input

/-! All quantities of one window are continuous in the law, because each of them
is a rational expression in finitely many means of continuous local readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate Topology

variable {I : Type*} {N : ℕ+}

@[fun_prop] theorem continuous_site (i j : Fin N) (x : I) :
    Continuous fun σ : I → Spin N => coord i j (σ x) :=
  (continuous_coord i j).comp (continuous_apply x)

@[fun_prop] theorem continuous_component (i : Fin N) (x : I) :
    Continuous fun σ : I → Spin N => (σ x).val i :=
  (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

@[fun_prop] theorem continuous_wave (i j : Fin N) (S : Finset I) (f : I → ℝ) :
    Continuous (wave (N := N) i j S f) := by unfold wave; fun_prop

@[fun_prop] theorem continuous_part (i : Fin N) (S : Finset I) (f : I → ℝ) :
    Continuous (part (N := N) i S f) := by unfold part; fun_prop

@[fun_prop] theorem continuous_source (i k : Fin N) (S : Finset I) (f : I → ℝ) (a t : ℝ) :
    Continuous (source (N := N) i k S f a t) := by unfold source; fun_prop

theorem corr_real (μ : Measure (I → Spin N)) (F : (I → Spin N) → ℝ) :
    corr μ (fun σ => (F σ : ℂ)) = ∫ σ, F σ ∂μ := by
  rw [corr, integral_complex_ofReal, Complex.ofReal_re]

/-- The means of continuous readings converge. -/
def Near {ι : Type*} (l : Filter ι) (m : ι → Measure (I → Spin N)) (μ : Measure (I → Spin N)) :
    Prop :=
  ∀ F : (I → Spin N) → ℂ, Continuous F → Tendsto (fun n => corr (m n) F) l (𝓝 (corr μ F))

variable {ι : Type*} {l : Filter ι} {m : ι → Measure (I → Spin N)} {μ : Measure (I → Spin N)}
  {i j k : Fin N} {S : Finset I} {f : I → ℝ}

theorem Near.real (h : Near l m μ) {F : (I → Spin N) → ℝ} (hF : Continuous F) :
    Tendsto (fun n => ∫ σ, F σ ∂m n) l (𝓝 (∫ σ, F σ ∂μ)) := by
  simpa only [corr_real] using h (fun σ => (F σ : ℂ)) (by fun_prop)

theorem Near.kernel (h : Near l m μ) (x y : I) :
    Tendsto (fun n => kernel (m n) i j x y) l (𝓝 (kernel μ i j x y)) :=
  h _ (by fun_prop)

theorem Near.level (h : Near l m μ) :
    Tendsto (fun n => level (m n) i j S f) l (𝓝 (level μ i j S f)) :=
  h _ (by fun_prop)

theorem Near.deficit (h : Near l m μ) :
    Tendsto (fun n => deficit (m n) i j S f) l (𝓝 (deficit μ i j S f)) :=
  (h.level.pow 2).sub ((h _ (by fun_prop)).div_const _)

theorem Near.reach (h : Near l m μ) (x : I) :
    Tendsto (fun n => reach (m n) i j S f x) l (𝓝 (reach μ i j S f x)) :=
  h _ (by fun_prop)

theorem Near.loss (h : Near l m μ) (x : I) :
    Tendsto (fun n => loss (m n) i j S f x) l (𝓝 (loss μ i j S f x)) :=
  (h.level.mul (h.reach x)).sub ((h _ (by fun_prop)).div_const _)

theorem Near.touch (h : Near l m μ) (B : Finset I) :
    Tendsto (fun n => touch (m n) i j S f B) l (𝓝 (touch μ i j S f B)) :=
  tendsto_finsetSum _ fun _ _ => (h _ (by fun_prop)).div_const _

theorem Near.leak (h : Near l m μ) (B : Finset I) :
    Tendsto (fun n => leak (m n) i j S f B) l (𝓝 (leak μ i j S f B)) :=
  tendsto_finsetSum _ fun x _ => ((h.reach x).pow 3).mul (h.loss x)

theorem Near.tiltMass (h : Near l m μ) (t : ℝ) :
    Tendsto (fun n => tiltMass (m n) i S f t) l (𝓝 (tiltMass μ i S f t)) :=
  h.real (by fun_prop)

theorem tiltMass_pos (μ : Measure (I → Spin N)) [IsProbabilityMeasure μ] [Countable I] (i : Fin N)
    (S : Finset I) (f : I → ℝ) (t : ℝ) : 0 < tiltMass μ i S f t := by
  refine integral_exp_pos (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_)
  exact .of_compactSpace _

theorem Near.lateral (h : Near l m μ) [IsProbabilityMeasure μ] [Countable I] (t : ℝ) (x y : I) :
    Tendsto (fun n => lateral (m n) i j S f t x y) l (𝓝 (lateral μ i j S f t x y)) :=
  ((h.real (by fun_prop)).const_mul 2).div (h.tiltMass t) (tiltMass_pos μ i S f t).ne'

theorem Near.core (h : Near l m μ) [IsProbabilityMeasure μ] [Countable I] (r : ℕ) (a t : ℝ)
    (x y : I) :
    Tendsto (fun n => core (m n) i j k S f r a t x y) l (𝓝 (core μ i j k S f r a t x y)) :=
  (h _ (by fun_prop)).div (h.tiltMass t) (tiltMass_pos μ i S f t).ne'

theorem Near.spread (h : Near l m μ) [IsProbabilityMeasure μ] [Countable I] (t : ℝ)
    (a : Fin 4 → I → I → ℝ) (x y : I) :
    Tendsto (fun n => spread (m n) i j k S f t a x y) l (𝓝 (spread μ i j k S f t a x y)) :=
  ((((h.core 4 _ _ x y).div_const _).add ((h.core 4 _ _ x y).div_const _)).add
    (((h.core 4 _ _ x y).const_mul _).div_const _)).add
    (((h.core 4 _ _ x y).const_mul _).div_const _)

/-- The spectral bounds pass to the limit, for every finite set of sites eventually. -/
theorem Bounds.of_near [l.NeBot] {C : ℝ} (h : Near l m μ) [IsProbabilityMeasure μ] [Countable I]
    (hb : ∀ᶠ n in l, Bounds C (m n) i j k S) : Bounds C μ i j k S where
  kernel_nonneg x y := ge_of_tendsto (h.kernel x y) (hb.mono fun _ q => q.kernel_nonneg x y)
  reach_nonneg f hf x := ge_of_tendsto (h.reach x) (hb.mono fun _ q => q.reach_nonneg f hf x)
  loss_nonneg f hf x := ge_of_tendsto (h.loss x) (hb.mono fun _ q => q.loss_nonneg f hf x)
  touch_le f hf B := le_of_tendsto_of_tendsto (h.touch B)
    (tendsto_finsetSum _ fun x _ => (h.reach x).pow 4) (hb.mono fun _ q => q.touch_le f hf B)
  lateral_nonneg f hf t ht x y := ge_of_tendsto (h.lateral t x y)
    (hb.mono fun _ q => q.lateral_nonneg f hf t ht x y)
  lateral_row f hf t ht x := le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun y _ => (h.lateral t x y).mul_const (f y)) (h.reach x)
    (hb.mono fun _ q => q.lateral_row f hf t ht x)
  lateral_le f hf t ht x y := le_of_tendsto_of_tendsto (h.lateral t x y)
    (((h.kernel x y).add (((h.reach x).mul (h.reach y)).const_mul _)).const_mul C)
    (hb.mono fun _ q => q.lateral_le f hf t ht x y)
  core_lateral f hf a t ha ht x y := le_of_tendsto_of_tendsto (h.core 4 a t x y)
    ((((h.lateral t x y).add ((((h.reach x).add (h.reach y)).pow 2).const_mul _)).pow 4).const_mul C)
    (hb.mono fun _ q => q.core_lateral f hf a t ha ht x y)

/-- The contact comparison for one window passes to the limit. -/
theorem contact_of_near [l.NeBot] {C t : ℝ} (h : Near l m μ) [IsProbabilityMeasure μ] [Countable I]
    {B : Finset I} {a : Fin 4 → I → I → ℝ}
    (hb : ∀ᶠ n in l, t ^ 2 * max 0 (touch (m n) i j S f B - 50 * t ^ 2 * leak (m n) i j S f B) ^ 2 ≤
      C * deficit (m n) i j S f * ∑ x ∈ B, ∑ y ∈ B, spread (m n) i j k S f t a x y) :
    t ^ 2 * max 0 (touch μ i j S f B - 50 * t ^ 2 * leak μ i j S f B) ^ 2 ≤
      C * deficit μ i j S f * ∑ x ∈ B, ∑ y ∈ B, spread μ i j k S f t a x y :=
  le_of_tendsto_of_tendsto
    (((tendsto_const_nhds.max ((h.touch B).sub ((h.leak B).const_mul _))).pow 2).const_mul _)
    ((h.deficit.const_mul C).mul (tendsto_finsetSum _ fun x _ =>
      tendsto_finsetSum _ fun y _ => h.spread t a x y)) hb

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
end
