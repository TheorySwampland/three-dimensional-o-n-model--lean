module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Kernel
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Prod
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior

/-! Two-colour bond sampling on the full lattice. Each colour and
oriented lattice bond has one independent uniform mark. A change of
couplings reuses precisely the same marks and retains the spin sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond

open MeasureTheory ProbabilityTheory StatisticalMechanics PhaseDiagram
open scoped ENNReal

abbrev Table := Fin 2 → LatticeBond → Bool
abbrev Sample := SpinConfiguration 2 × Table
abbrev Mark := Fin 2 × LatticeBond → unitInterval

def uniform : Measure Mark := Measure.infinitePi fun _ => volume

instance : IsProbabilityMeasure uniform := by unfold uniform; infer_instance

variable (J : LatticeBond → ℝ)

def opening (i : Fin 2) (e : LatticeBond) (σ : SpinConfiguration 2) : ℝ :=
  1 - Real.exp (-(2 * J e * max ((σ e.1).val i * (σ (target e)).val i) 0))

theorem continuous_opening (i : Fin 2) (e : LatticeBond) : Continuous (opening J i e) := by
  unfold opening
  fun_prop

theorem opening_mem (hJ : 0 ≤ J) (i : Fin 2) (e : LatticeBond) (σ : SpinConfiguration 2) :
    opening J i e σ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold opening
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (mul_nonneg zero_le_two (hJ e)) (le_max_right _ _)))),
    sub_le_self _ (Real.exp_pos _).le⟩

def coin (p : ℝ) (u : unitInterval) : Bool := if u.val < p then true else false

def sample (σ : SpinConfiguration 2) (u : Mark) : Sample :=
  (σ, fun i e => coin (opening J i e σ) (u (i,e)))

theorem measurable_sample :
    Measurable fun p : SpinConfiguration 2 × Mark => sample J p.1 p.2 := by
  refine measurable_fst.prodMk (Measurable.of_eval fun i => Measurable.of_eval fun e => ?_)
  exact Measurable.ite (measurableSet_lt
    (measurable_subtypeVal.comp ((measurable_pi_apply (i,e)).comp measurable_snd))
    ((continuous_opening J i e).measurable.comp measurable_fst)) measurable_const measurable_const

theorem measurable_sample_at (σ : SpinConfiguration 2) : Measurable (sample J σ) :=
  (measurable_sample J).comp measurable_prodMk_left

def kernel : Kernel (SpinConfiguration 2) Sample where
  toFun σ := uniform.map (sample J σ)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro E hE
    simp only [Measure.map_apply (measurable_sample_at J _) hE]
    have : IsFiniteMeasure uniform := inferInstance
    exact measurable_measure_prodMk_left_finite (ν := uniform) (measurable_sample J hE)

instance : IsMarkovKernel (kernel J) :=
  ⟨fun σ => (Measure.isProbabilityMeasure_map_iff
    (measurable_sample_at J σ).aemeasurable).mpr inferInstance⟩

theorem kernel_apply (σ : SpinConfiguration 2) {E : Set Sample} (hE : MeasurableSet E) :
    kernel J σ E = uniform (sample J σ ⁻¹' E) :=
  Measure.map_apply (measurable_sample_at J σ) hE

theorem keeps (σ : SpinConfiguration 2) : ∀ᵐ ω ∂kernel J σ, ω.1 = σ :=
  ae_map_iff (measurable_sample_at J σ).aemeasurable
    (measurableSet_eq_fun measurable_fst measurable_const) |>.mpr (.of_forall fun _ => rfl)

/-- Attach the bond experiment to a spin law without changing any
observable of the spins. -/
def law (μ : ProbabilityMeasure (SpinConfiguration 2)) : ProbabilityMeasure Sample :=
  ⟨μ.toMeasure.bind (kernel J), isProbabilityMeasure_bind (kernel J).aemeasurable
    (.of_forall fun _ => inferInstance)⟩

theorem map_spin (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    (law J μ).toMeasure.map Prod.fst = μ.toMeasure :=
  Wall.map_spin measurable_fst rfl (keeps J)

/-- Even on the null sets of the marks, an open bond carries two
strictly nonzero spins of the same sign in its colour. -/
theorem same_sign (σ : SpinConfiguration 2) (u : Mark) (i : Fin 2) (e : LatticeBond)
    (h : (sample J σ u).2 i e = true) :
    0 < (σ e.1).val i * (σ (target e)).val i := by
  by_contra! hle
  simp [sample, coin, opening, max_eq_right hle, (u (i,e)).property.1.not_gt] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
end
