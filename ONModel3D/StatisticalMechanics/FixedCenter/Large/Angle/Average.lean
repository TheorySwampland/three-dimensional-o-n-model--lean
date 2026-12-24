module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Turn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral

/-! Weighted averages over the angles of a set of sites, as functions of the
whole configuration. They are the conditional expectations in
uniform-phase-diagram/center/angle.md, lines 55–72. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang

variable {N : ℕ+} {i j : Fin N} (h : i ≠ j) {I L : Type} (ι : L → I)

/-- Rotate the plane at the sites in the range of the map. -/
def move (y : L → Circle) (σ : I → Spin N) : I → Spin N :=
  turn h (Function.extend ι y 1) σ

theorem move_mul (y z : L → Circle) (σ : I → Spin N) :
    move h ι y (move h ι z σ) = move h ι (y * z) σ := by
  rw [move, move, turn_mul, move, ← Function.extend_mul, one_mul]

theorem move_apply (hι : Function.Injective ι) (y : L → Circle) (σ : I → Spin N) (l : L) :
    move h ι y σ (ι l) = turnSpin h (y l) (σ (ι l)) := by
  rw [move, turn, hι.extend_apply]

theorem move_of_notMem (y : L → Circle) (σ : I → Spin N) {x : I} (hx : ∀ l, ι l ≠ x) :
    move h ι y σ x = σ x := by
  rw [move, turn, Function.extend_apply' _ _ _ (by simpa using hx), Pi.one_apply, turnSpin_one]

theorem continuous_extend : Continuous (fun y : L → Circle => Function.extend ι y 1) := by
  classical
  refine continuous_pi fun x => ?_
  by_cases hx : ∃ l, ι l = x
  · simp only [Function.extend, dite_eq_left hx]
    exact continuous_apply _
  · simp only [Function.extend_apply' _ _ _ hx]
    exact continuous_const

theorem continuous_move :
    Continuous (fun p : (L → Circle) × (I → Spin N) => move h ι p.1 p.2) :=
  (continuous_turn h).comp (((continuous_extend ι).comp continuous_fst).prodMk continuous_snd)

theorem continuous_orbit (σ : I → Spin N) : Continuous (fun y => move h ι y σ) :=
  (continuous_move h ι).comp (continuous_id.prodMk continuous_const)

theorem move_preserving [Fintype I] (y : L → Circle) :
    MeasurePreserving (move (N := N) h ι y) (prior I N) (prior I N) := turn_preserving h _

/-- A function which does not change under the rotations. -/
def Steady {A : Type*} (F : (I → Spin N) → A) : Prop := ∀ y σ, F (move h ι y σ) = F σ

variable [Fintype L] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {w g : (I → Spin N) → ℝ} {F G : (I → Spin N) → V}

/-- The total weight of an orbit. -/
def mass (w : (I → Spin N) → ℝ) (σ : I → Spin N) : ℝ := ∫ y, w (move h ι y σ) ∂XY.product L

/-- The weighted average over an orbit. -/
def average (w : (I → Spin N) → ℝ) (F : (I → Spin N) → V) (σ : I → Spin N) : V :=
  (mass h ι w σ)⁻¹ • ∫ y, w (move h ι y σ) • F (move h ι y σ) ∂XY.product L

omit [NormedSpace ℝ V] in
theorem integrable_orbit (hF : Continuous F) (σ : I → Spin N) :
    Integrable (fun y => F (move h ι y σ)) (XY.product L) :=
  (hF.comp (continuous_orbit h ι σ)).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem mass_pos (hw : Continuous w) (hp : ∀ σ, 0 < w σ) (σ : I → Spin N) : 0 < mass h ι w σ := by
  rw [mass, integral_pos_iff_support_of_nonneg (fun _ => (hp _).le) (integrable_orbit h ι hw σ),
    Set.eq_univ_of_forall (s := Function.support fun y => w (move h ι y σ)) fun _ => (hp _).ne',
    measure_univ]
  exact zero_lt_one

theorem integral_move (F : (I → Spin N) → V) (z : L → Circle) (σ : I → Spin N) :
    (∫ y, F (move h ι y (move h ι z σ)) ∂XY.product L) = ∫ y, F (move h ι y σ) ∂XY.product L := by
  simp only [move_mul, mul_comm _ z]
  exact integral_mul_left_eq_self (μ := XY.product L) (fun y => F (move h ι y σ)) z

theorem mass_steady (w : (I → Spin N) → ℝ) : Steady h ι (mass h ι w) :=
  fun z σ => integral_move h ι w z σ

theorem average_steady (w : (I → Spin N) → ℝ) (F : (I → Spin N) → V) :
    Steady h ι (average h ι w F) := fun z σ => by
  rw [average, mass_steady h ι w z σ, integral_move h ι (fun σ => w σ • F σ) z σ, average]

theorem continuous_integral_orbit (hF : Continuous F) :
    Continuous fun σ => ∫ y, F (move h ι y σ) ∂XY.product L := by
  have hc : Continuous (Function.uncurry fun (σ : I → Spin N) y => F (move h ι y σ)) :=
    hF.comp ((continuous_move h ι).comp continuous_swap)
  refine continuousOn_univ.mp ?_
  exact continuousOn_integral_of_compact_support isCompact_univ hc.continuousOn
    (fun _ y _ hy => (hy (Set.mem_univ y)).elim)

theorem continuous_average (hw : Continuous w) (hp : ∀ σ, 0 < w σ) (hF : Continuous F) :
    Continuous (average h ι w F) :=
  ((continuous_integral_orbit h ι hw).inv₀ fun σ => (mass_pos h ι hw hp σ).ne').smul
    (continuous_integral_orbit h ι (hw.smul hF))

/-- An invariant factor passes through the average. -/
theorem average_smul (hg : Steady h ι g) (w : (I → Spin N) → ℝ) (F : (I → Spin N) → V)
    (σ : I → Spin N) : average h ι w (fun σ => g σ • F σ) σ = g σ • average h ι w F σ := by
  simp only [average, hg _ σ, smul_comm _ (g σ), integral_smul]

variable [Fintype I]

instance sFinite_prior : SFinite (prior I N) := @instSFiniteOfSigmaFinite _ _ _ inferInstance

variable [CompleteSpace V]

theorem integral_eq (hF : Continuous F) :
    (∫ σ, F σ ∂prior I N) = ∫ σ, ∫ y, F (move h ι y σ) ∂XY.product L ∂prior I N := by
  have hc : Continuous (Function.uncurry fun (σ : I → Spin N) y => F (move h ι y σ)) :=
    hF.comp ((continuous_move h ι).comp continuous_swap)
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have he (y : L → Circle) : (∫ σ, F (move h ι y σ) ∂prior I N) = ∫ σ, F σ ∂prior I N := by
    have hm := move_preserving (N := N) h ι y
    refine (integral_map hm.measurable.aemeasurable ?_).symm.trans (by rw [hm.map_eq])
    exact hF.aestronglyMeasurable
  simp only [he, integral_const, probReal_univ, one_smul]

/-- An invariant multiple of the weight may be integrated along the orbits first. -/
theorem integral_average (hw : Continuous w) (hp : ∀ σ, 0 < w σ) (hF : Continuous F)
    (hc : Continuous g) (hg : Steady h ι g) :
    (∫ σ, (g σ * w σ) • F σ ∂prior I N) = ∫ σ, (g σ * w σ) • average h ι w F σ ∂prior I N := by
  have ha := continuous_average h ι hw hp hF
  rw [integral_eq h ι (F := fun σ => (g σ * w σ) • F σ) ((hc.mul hw).smul hF),
    integral_eq h ι (F := fun σ => (g σ * w σ) • average h ι w F σ) ((hc.mul hw).smul ha)]
  congr 1
  funext σ
  simp only [hg _ σ, average_steady h ι w F _ σ, mul_smul, integral_smul]
  have hs : (∫ y, w (move h ι y σ) • average h ι w F σ ∂XY.product L) =
      mass h ι w σ • average h ι w F σ := integral_smul_const _ _
  rw [hs, average, smul_inv_smul₀ (mass_pos h ι hw hp σ).ne']

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
