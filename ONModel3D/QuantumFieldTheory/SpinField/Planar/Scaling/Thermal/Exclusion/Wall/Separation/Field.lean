module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Window

/-! The vacuum joint characteristic tests are automatic on the selected
realization. For the charged law one can take a single spin test and
use the prescribed probe normalization on the very same meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Window

open MeasureTheory Filter Critical QFTInfra.Foundation
open NonGaussian (betaChi)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι I : Type*} {l : Filter ι} {u : ℕ → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {t : ℝ} {k : ℕ}
  {j : ι → ℕ} {f : ι → Pair}

def exponential (g : SpinTest 2) : Field 2 →ᵇ ℂ :=
  .ofNormedAddCommGroup (fun ω => Complex.exp ((ω g : ℂ) * Complex.I))
    ((Complex.continuous_ofReal.comp (continuous_eval_const g)).mul continuous_const).cexp
    1 (fun _ => (Complex.norm_exp_ofReal_mul_I _).le)

variable (W : Window t I)

theorem measurable : Measurable W.observe :=
  Measurable.of_eval fun _ => (continuous_eval_const _).measurable

def combine (a : Fin k → I) (b : Fin k → ℝ) : SpinTest 2 :=
  ∑ i, b i • componentTest (N := 2) (W.colour (a i)) (W.test (a i))

theorem combine_inside (a : Fin k → I) (b : Fin k → ℝ) (x : Point 2)
    (hx : W.combine a b x ≠ 0) : t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t := by
  by_contra h
  apply hx
  rw [combine,sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : W.test (a i) x = 0 := Classical.byContradiction fun hh => h (W.inside (a i) x hh)
  change b i • (W.test (a i) x • EuclideanSpace.single (W.colour (a i)) (1 : ℝ)) = 0
  rw [he,zero_smul,smul_zero]

theorem combine_eq (a : Fin k → I) (b : Fin k → ℝ) (ω : Field 2) :
    character b (select a (W.observe ω)) = exponential (W.combine a b) ω := by
  change _ = Complex.exp ((ω (W.combine a b) : ℂ) * Complex.I)
  simp only [combine,map_sum,map_smul,smul_eq_mul]
  rfl

theorem vacuum_phase (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hj : Tendsto j l atTop) (g : SpinTest 2) :
    Tendsto (fun i => ∫ σ, exponential g (normalized h (j i) σ) ∂vacuum) l
      (𝓝 (∫ ω, exponential g ω ∂Q.toMeasure)) := by
  have he := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp
    (h.limit.1.comp hj) (exponential g)
  refine he.congr fun i => ?_
  change (∫ ω, exponential g ω ∂(law ν S (probeUnit ν S p) (mesh h (j i))).toMeasure) = _
  rw [law, ProbabilityMeasure.toMeasure_map, integral_map
    ((lattice_scaled hS (probeUnit ν S p)) _).1.aemeasurable
    (exponential g).continuous.aestronglyMeasurable]
  change (∫ σ, exponential g (normalized h (j i) σ) ∂ν.toMeasure) = _
  exact congrArg (fun M : ProbabilityMeasure (SpinConfiguration 2) =>
    ∫ σ, exponential g (normalized h (j i) σ) ∂M.toMeasure)
      (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)

/-- Only the source-weighted characteristic expectations are left.
Their limiting law need only be defined on this family of readings. -/
def phase (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (hj : Tendsto j l atTop)
    (M : ProbabilityMeasure (I → ℝ))
    (hs : (Q.toMeasure.map W.observe).MutuallySingular M.toMeasure)
    (hc : ∀ {k : ℕ} (a : Fin k → I) (b : Fin k → ℝ), Tendsto
      (fun i => ∫ σ, (f i).source σ • exponential (W.combine a b) (normalized h (j i) σ)
        ∂vacuum) l (𝓝 (∫ x, character b (select a x) ∂M.toMeasure))) :
    Phase l t (u ∘ j) f I where
  table := W.table h hν hS hp ht j
  plain := Q.map W.observe
  charged := M
  singular := hs
  first a b := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map W.measurable.aemeasurable (f := fun y => character b (select a y))
      ((continuous_character b).measurable.comp (measurable_select a)).aestronglyMeasurable]
    simp only [Function.comp_apply, table_read, combine_eq]
    exact vacuum_phase h hν hS hj _
  second a b := by
    simp only [Function.comp_apply, table_read, combine_eq]
    exact hc a b

/-- The same source test covers all finite words if the charged magnetic
limit is given as a field law on ordinary vector tests. -/
def of_field (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ht : 0 < t) (hj : Tendsto j l atTop)
    (M : FieldLaw 2)
    (hs : (Q.toMeasure.map W.observe).MutuallySingular (M.toMeasure.map W.observe))
    (hc : ∀ g : SpinTest 2, (∀ x, g x ≠ 0 → t / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * t) →
      Tendsto (fun i => ∫ σ, (f i).source σ • exponential g (normalized h (j i) σ) ∂vacuum)
        l (𝓝 (∫ ω, exponential g ω ∂M.toMeasure))) :
    Phase l t (u ∘ j) f I := by
  refine W.phase h hν hS hp ht hj (M.map W.observe) hs fun a b => ?_
  rw [ProbabilityMeasure.toMeasure_map, integral_map W.measurable.aemeasurable (f := fun y => character b (select a y))
    ((continuous_character b).measurable.comp (measurable_select a)).aestronglyMeasurable]
  simp only [combine_eq]
  exact hc _ (W.combine_inside a b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Window
