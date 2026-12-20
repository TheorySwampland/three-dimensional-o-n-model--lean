module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.AngleLaw
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Square
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Square recovery for projected spins, continuity/state.md, line 23,
and continuity/resample.md, line 138. The angle at a resampled site has
a uniform reference law even when the other coordinates are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory Filter
open QuantumFieldTheory.SpinField.Critical
open Length (exteriorAngle)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem measurable_angle (i j : Fin N) :
    Measurable fun s : Spin N => Circle.exp (Charge.coord i j s).arg :=
  Circle.exp.continuous.measurable.comp
    (Complex.measurable_arg.comp (Charge.continuous_coord i j).measurable)

theorem measurable_exteriorAngle (i j : Fin N) : Measurable (exteriorAngle i j) :=
  Measurable.of_eval fun x =>
    XY.point.symm.continuous.measurable.comp ((measurable_angle i j).comp (measurable_pi_apply x))

theorem angle_preserving (hij : i ≠ j) :
    MeasurePreserving (fun s : Spin N => Circle.exp (Charge.coord i j s).arg)
      (sphereLaw N) XY.uniform := by
  refine ⟨measurable_angle i j, ?_⟩
  rw [← (Charge.joinSpin_preserving hij).map_eq,
    Measure.map_map (measurable_angle i j) (Charge.continuous_joinSpin hij).measurable]
  refine (Measure.map_congr ?_).trans measurePreserving_snd.map_eq
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Charge.ae_discRadius_pos i j)] with p hp
  rcases p with ⟨u,z⟩
  change Circle.exp (Charge.coord i j (Charge.joinSpin hij (u,z))).arg = z
  rw [Charge.coord_joinSpin, Complex.arg_ofReal_mul hp, Circle.exp_arg]

/-- The exterior reading can be merely measurable because the angle of a
spin with vanishing planar projection need not depend continuously on it. -/
theorem ae_square_ne (hij : i ≠ j) (hg : IsGibbsState β μ) (x : Site)
    (F : SpinConfiguration N → Circle) (hf : Measurable F)
    (he : ∀ σ (η : Pattern N {x}), F (fillRegion {x} σ η) = F σ) :
    ∀ᵐ σ ∂μ.toMeasure, XY.point (exteriorAngle i j σ x) ^ 2 ≠ F σ := by
  have hx : Measurable fun σ : SpinConfiguration N => exteriorAngle i j σ x :=
    (measurable_pi_apply x).comp (measurable_exteriorAngle i j)
  have hs : Measurable fun σ : SpinConfiguration N => XY.point (exteriorAngle i j σ x) ^ 2 :=
    (XY.point.continuous.pow 2).measurable.comp hx
  have hm : MeasurableSet {σ : SpinConfiguration N |
      XY.point (exteriorAngle i j σ x) ^ 2 ≠ F σ} :=
    (measurableSet_eq_fun hs hf).compl
  rw [← (gibbs_iff_specification β μ).mp hg {x}, Measure.ae_comp_iff hm]
  apply Eventually.of_forall
  intro σ
  let b := fun y => (σ y).val
  change ∀ᵐ τ ∂(volumeLaw β {x} b σ).toMeasure, XY.point (exteriorAngle i j τ x) ^ 2 ≠ F τ
  rw [volumeLaw, ProbabilityMeasure.toMeasure_map,
    ae_map_iff (continuous_fill {x} σ).measurable.aemeasurable hm]
  have hac : (patternLaw β {x} b).toMeasure ≪ reference N {x} :=
    withDensity_absolutelyContinuous _ _
  let k : ↥({x} : Finset Site) := ⟨x, Finset.mem_singleton_self x⟩
  have hp := (angle_preserving hij).comp
    (measurePreserving_eval (fun _ : ↥({x} : Finset Site) => sphereLaw N) k)
  apply hac.ae_le
  filter_upwards [hp.quasiMeasurePreserving.ae (XY.uniform_square_ne (F σ))] with η hη
  rw [he, exteriorAngle, Homeomorph.apply_symm_apply, fillRegion,
    dite_eq_left (Finset.mem_singleton_self x)]
  exact hη

theorem ae_squareRegular (hij : i ≠ j) (hg : IsGibbsState β μ) :
    ∀ᵐ σ ∂μ.toMeasure, XY.SquareRegular (exteriorAngle i j σ) := by
  unfold XY.SquareRegular
  simp only [ae_all_iff]
  intro x y z w hy hz hw b c
  let F := fun σ => XY.signed b (XY.ratio σ z w) / XY.signed c (XY.ratio σ y w) *
    (XY.point (σ y) * XY.point (σ z))
  have hf : Continuous F :=
    (((XY.continuous_signed b).comp (XY.continuous_ratio z w)).div'
      ((XY.continuous_signed c).comp (XY.continuous_ratio y w))).mul
      ((XY.point.continuous.comp (continuous_apply y)).mul
        (XY.point.continuous.comp (continuous_apply z)))
  have he (σ) (η : Pattern N {x}) :
      F (exteriorAngle i j (fillRegion {x} σ η)) = F (exteriorAngle i j σ) := by
    simp [F, XY.ratio, exteriorAngle, fillRegion, hy, hz, hw]
  filter_upwards [ae_square_ne hij hg x (F ∘ exteriorAngle i j)
    (hf.measurable.comp (measurable_exteriorAngle i j)) he] with σ hσ
  intro heq
  rw [XY.ratio, XY.ratio, div_mul_div_comm, div_eq_iff_eq_mul] at heq
  exact hσ ((sq _).trans heq)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
