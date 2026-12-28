module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Velocity
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! Build the comparison data directly from the integral equations and
the polynomial evaluation, for any absolutely continuous control. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set MeasureTheory

variable {E T F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ℝ → Type*} [∀ r, NormedAddCommGroup (U r)] [∀ r, NormedSpace ℝ (U r)]
    {k : ℕ}

theorem smooth_partialSum (p : FormalMultilinearSeries ℝ E T) (k : ℕ) :
    ContDiff ℝ 1 (p.partialSum (k+1)) := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (derivative_partialSum p k x).differentiableAt, ?_⟩
  rw [show fderiv ℝ (p.partialSum (k+1)) = p.derivSeries.partialSum k from
    funext fun x => (derivative_partialSum p k x).fderiv]
  exact p.derivSeries.partialSum_continuous k

theorem Travel.integrable_apply {v v' : ℝ → E} (h : Travel v v') {L : ℝ → E →L[ℝ] T}
    (hc : ContinuousOn L (Icc 0 1)) :
    IntervalIntegrable (fun u => L u (v' u)) volume 0 1 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi := hc.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hm := (ContinuousLinearMap.id ℝ (E →L[ℝ] T)).aestronglyMeasurable_comp₂
    hi.def'.aestronglyMeasurable h.integrable.def'.aestronglyMeasurable
  refine intervalIntegrable_iff.mpr (((h.integrable.norm.const_mul B).def').mono' hm ?_)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
  have hu' := uIoc_subset_uIcc hu
  rw [uIcc_of_le zero_le_one] at hu'
  exact (L u).le_of_opNorm_le_of_le (hB u hu') le_rfl

variable {P : Flow E U} {A : Operator E U} {C : ℝ} {Y : FormalMultilinearSeries ℝ E T}
    {q : FormalMultilinearSeries ℝ E F} {g : FormalMultilinearSeries ℝ E E}
    {W : T → E →L[ℝ] F} {D : T → E →L[ℝ] E}

/-- The field along the stationary table trajectory is continuous at
every weaker weight. -/
theorem Operator.Bounds.fixed (h : A.Bounds C) (hp : A.Along P)
    (hc : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (P.table r).reference (Icc 0 1)) :
    ContinuousOn P.drift.fixed (Icc 0 1) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (P.table r).fixed (Icc 0 1) := by
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  constructor
  · apply ContinuousOn.congr (f := A.feedback ∘ (P.table 1).reference)
      _ (fun t ht => (hp.drift t ht).2)
    exact fun t ht => (h.drift _ (hp.mem 1 h1 t ht).2).1.continuousAt.comp_continuousWithinAt
      (hc 1 h1 t ht)
  intro r hr
  have hs : r / 2 ∈ Ioo 0 r := ⟨half_pos hr.1, half_lt_self hr.1⟩
  have hs' : r / 2 ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans hr.2⟩
  apply ContinuousOn.congr (f := A.response r (r / 2) ∘ (P.table (r / 2)).reference)
    _ (fun t ht => (hp.table r hr _ hs t ht).2)
  exact fun t ht => (h.table r hr _ hs _ (hp.mem _ hs' t ht).2).1.continuousAt.comp_continuousWithinAt
    (hc _ hs' t ht)

theorem Flow.Solution.of_evaluation [FiniteDimensional ℝ E]
    (h : A.Bounds C) (hp : A.Along P) (he : Evaluation P k Y q g W D)
    (h₀ : P.v 0 = 0) (ha : AbsolutelyContinuousOnInterval P.v 0 1)
    (hv : P.velocity = deriv P.v)
    (hc : ∀ r ∈ Ioc (0 : ℝ) 1, ContinuousOn (P.table r).reference (Icc 0 1))
    (hb : ∃ B : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(P.table r).actual (P.v t)‖ + ‖(P.table r).reference t‖ ≤ B)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, P.drift.reference t =
      P.drift.actual 0 + ∫ u in (0 : ℝ)..t, P.drift.fixed u (P.velocity u))
    (ht : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, (P.table r).reference t =
      (P.table r).actual 0 + ∫ u in (0 : ℝ)..t, (P.table r).fixed u (P.velocity u)) :
    P.Solution A := by
  have hv' : Travel P.v P.velocity := hv.symm ▸ Travel.of_ac h₀ ha
  obtain ⟨hD, hW⟩ := h.fixed hp hc
  refine ⟨hv', ⟨he.drift.symm ▸ smooth_partialSum g k, hv'.integrable_apply hD, hd⟩,
    fun r hr => ⟨?_, hv'.integrable_apply (hW r hr), ht r hr⟩, hb, hp⟩
  obtain ⟨L, _, he', _⟩ := he.rows r hr
  rw [he']
  exact L.contDiff.comp (smooth_partialSum q k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
