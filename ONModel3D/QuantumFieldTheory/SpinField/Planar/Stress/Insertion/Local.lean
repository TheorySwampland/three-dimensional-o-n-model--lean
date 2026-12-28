module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation
open Filter MeasureTheory
open scoped Topology ContDiff

/-! Local integrability of an antipodal slice.

The pair center and the half-displacement form independent coordinates.
Fubini first gives a good displacement. Conformal similarities then
carry it to any nonzero displacement. -/

namespace Insertion

variable {n : ℕ}

/-- The compact moment hypothesis controls the absolute integral of
the magnetic kernel on compact sets, including all diagonals. -/
theorem magnetic_locallyIntegrable {μ : FieldLaw 2} {K : Kernel 2}
    (hm : RepresentsCompactMoments μ K) (l : Fin n → Fin 2) :
    LocallyIntegrable (K n l) := by
  apply locallyIntegrable_iff.mpr
  intro L hL
  obtain ⟨R, hR⟩ := hL.exists_bound_of_continuousOn continuous_id.continuousOn
  let b : ContDiffBump (0 : Point 2) := ⟨|R| + 1, |R| + 1 + 1, by positivity, lt_add_one _⟩
  let g : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hi := (hm n l (fun _ => g) fun _ => b.hasCompactSupport).1
  refine hi.integrableOn.congr_fun ?_ hL.measurableSet
  intro x hx
  have hg (i : Fin n) : g (x i) = 1 := by
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_pi_norm x i).trans ((hR x hx).trans
      ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one)))
  simp [hg]

/-- Lebesgue measure after a linear change of coordinates is a finite
multiple of the reference Haar measure. -/
theorem local_pullback {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [MeasureSpace E] [MeasureSpace F] [BorelSpace E] [BorelSpace F]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [Measure.IsAddHaarMeasure (volume : Measure F)]
    (e : E ≃ₗ[ℝ] F) {f : F → ℝ} (hf : LocallyIntegrable f) : LocallyIntegrable (f ∘ e) := by
  apply (locallyIntegrable_map_homeomorph e.toContinuousLinearEquiv.toHomeomorph).mp
  change LocallyIntegrable f (Measure.map e volume)
  rw [Measure.isAddLeftInvariant_eq_smul (Measure.map e volume) volume]
  apply locallyIntegrable_iff.mpr
  intro L hL
  rw [IntegrableOn, Measure.restrict_smul]
  exact (hf.integrableOn_isCompact hL).smul_measure_nnreal

/-- `u` is a half-displacement. The first two points have opposite offsets
from the same center, followed by the unchanged spectator tuple. -/
def pairConfig (u : Point 2) (p : Point 2 × Config 2 n) : Config 2 (n + 2) :=
  Fin.cons (p.1 + u) (Fin.cons (p.1 - u) p.2)

private def pairEquiv (n : ℕ) : (Point 2 × Point 2 × Config 2 n) ≃ₗ[ℝ] Config 2 (n + 2) where
  toFun x := pairConfig x.1 x.2
  invFun y :=
    ((1 / 2 : ℝ) • (y 0 - y (Fin.succ 0)), (1 / 2 : ℝ) • (y 0 + y (Fin.succ 0)),
      fun i => y i.succ.succ)
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    · simp [pairConfig, add_add_add_comm]
    · simp [pairConfig, add_sub_add_comm]
    · simp [pairConfig]
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    · simp [pairConfig, smul_add]
    · simp [pairConfig, smul_sub]
    · simp [pairConfig]
  left_inv x := by
    rcases x with ⟨u, x, y⟩
    simp only [pairConfig, Fin.cons_zero, Fin.cons_succ, Prod.mk.injEq, and_true]
    constructor <;> funext i <;> simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul] <;> ring
  right_inv y := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun _ => ?_) j) i
    · funext j
      simp [pairConfig]
      ring
    · funext j
      simp [pairConfig]
      ring
    · simp [pairConfig]

theorem windowVolume (n : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Point 2 × Config 2 n)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  exact Measure.prod.instIsAddHaarMeasure (volume : Measure (Point 2))
    (volume : Measure (Config 2 n))

/-- All but a null set of half-displacements have locally integrable slices.
The countable exhaustion is taken before selecting the displacement. -/
theorem ae_local_pair {F : Config 2 (n + 2) → ℝ} (hf : LocallyIntegrable F) :
    ∀ᵐ u : Point 2, LocallyIntegrable (F ∘ pairConfig (n := n) u) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 (n + 2))) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin (n + 2) => (volume : Measure (Point 2)))
  let := windowVolume n
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2 × Point 2 × Config 2 n)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Point 2))
      (volume : Measure (Point 2 × Config 2 n))
  have hi := local_pullback (pairEquiv n) hf
  have ht (m : ℕ) : ∀ᵐ u : Point 2, u ∈ Metric.closedBall 0 (m : ℝ) →
      IntegrableOn (F ∘ pairConfig u) (Metric.closedBall 0 (m : ℝ)) := by
    have h := hi.integrableOn_isCompact
      ((isCompact_closedBall 0 (m : ℝ)).prod (isCompact_closedBall 0 (m : ℝ)))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp h.prod_right_ae
  filter_upwards [ae_all_iff.mpr ht] with u hu
  apply locallyIntegrable_iff.mpr
  intro L hL
  obtain ⟨R, hR⟩ := hL.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_ge (max ‖u‖ R)
  refine (hu m (by simpa using (le_max_left _ _).trans hm)).mono_set ?_
  intro p hp
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hR p hp).trans ((le_max_right _ _).trans hm)

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
