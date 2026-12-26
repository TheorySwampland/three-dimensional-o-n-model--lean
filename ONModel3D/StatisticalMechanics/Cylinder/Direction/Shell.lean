module

public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Move

/-! Centers in the outer shell can all be tested after the same enlargement of a cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction

open MeasureTheory Vacuum
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+} {t ε : ℝ}

open Metric Set

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → SpinSpace N} {z : SpinSpace N}

def annulus (z : SpinSpace N) (t : ℝ) : Set (SpinSpace N) :=
  closedBall 0 (‖z‖ + t) \ closedBall 0 ‖z‖

theorem measurable_annulus (z : SpinSpace N) (t : ℝ) :
    MeasurableSet (annulus z t) := measurableSet_closedBall.diff measurableSet_closedBall

theorem align {y : SpinSpace N} (hy : y ∈ annulus z t) :
    ∃ g : GroupO N, ‖orthogonal g z - y‖ ≤ t := by
  simp only [annulus, Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le] at hy
  have hy0 : 0 < ‖y‖ := (norm_nonneg _).trans_lt hy.2
  have h : ‖z‖ = ‖(‖z‖ / ‖y‖) • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hy0.ne']
  obtain ⟨g, hg⟩ := transitive h
  refine ⟨g, ?_⟩
  have hp : (‖z‖ / ‖y‖) • y - y = (‖z‖ / ‖y‖ - 1) • y := by rw [sub_smul, one_smul]
  rw [hg, hp, norm_smul, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr ((div_lt_one hy0).mpr hy.2)), neg_mul, sub_mul, one_mul,
    div_mul_cancel₀ _ hy0.ne']
  linarith only [hy.1]

def Invariant (μ : Measure Ω) (F : Ω → SpinSpace N) : Prop :=
  ∀ g : GroupO N, ∃ U : Ω → Ω, MeasurePreserving U μ μ ∧ ∀ s, F (U s) = orthogonal g (F s)

omit [IsProbabilityMeasure μ] in
theorem Invariant.enlarge (hinv : Invariant μ F) (hF : Measurable F)
    {y : SpinSpace N} (hy : y ∈ annulus z t) :
    μ {x | ‖F x - z‖ ≤ t} ≤ μ {x | ‖F x - y‖ ≤ 2 * t} := by
  obtain ⟨g,hg⟩ := align hy
  obtain ⟨U,hU,he⟩ := hinv g
  have hm : MeasurableSet {x | ‖F x - y‖ ≤ 2 * t} :=
    measurableSet_le (hF.sub measurable_const).norm measurable_const
  rw [← hU.measure_preimage hm.nullMeasurableSet]
  apply measure_mono
  intro x hx
  change ‖F (U x) - y‖ ≤ 2 * t
  rw [he, two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (orthogonal g z) _).trans (add_le_add ?_ hg)
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  exact hx

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Direction
end
