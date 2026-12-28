module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Flow
import Mathlib.Tactic.Positivity

/-! Evaluation in a reserve space followed by the contraction to each
weaker weight. The same neighborhood controls the entire path and all
weights, including those arbitrarily close to the reserve. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Filter Set Meet
open scoped Topology ENNReal

variable {ι E T F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : ℝ → Type*} [∀ r, NormedAddCommGroup (U r)] [∀ r, NormedSpace ℝ (U r)]
    {W : T → E →L[ℝ] F} {D : T → E →L[ℝ] E} {k : ℕ}

/-- The input table is taken in the strong space `T`. The control
operator takes its values in a weaker space `F` before projection. -/
structure Evaluation (P : Flow E U) (k : ℕ) (Y : FormalMultilinearSeries ℝ E T)
    (q : FormalMultilinearSeries ℝ E F) (g : FormalMultilinearSeries ℝ E E)
    (W : T → E →L[ℝ] F) (D : T → E →L[ℝ] E) : Prop where
  drift : P.drift.actual = g.partialSum (k+1)
  last : ∀ t ∈ Icc (0 : ℝ) 1, P.drift.field t = D (Y.partialSum (k+1) (P.v t))
  rows : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ L : F →L[ℝ] U r, ‖L‖ ≤ 1 ∧
    (P.table r).actual = L ∘ q.partialSum (k+1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
    (P.table r).field t = L.comp (W (Y.partialSum (k+1) (P.v t)))

theorem Evaluation.project {P : Flow E U} {Y : FormalMultilinearSeries ℝ E T}
    {q : FormalMultilinearSeries ℝ E F} {g : FormalMultilinearSeries ℝ E E}
    (h : Evaluation P k Y q g W D) {r t : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (P.table r).defect P.v t ≤
      ‖fderiv ℝ (q.partialSum (k+1)) (P.v t) - W (Y.partialSum (k+1) (P.v t))‖ := by
  obtain ⟨L, hL, ha, hf⟩ := h.rows r hr
  have hd := (derivative_partialSum q k (P.v t)).differentiableAt.hasFDerivAt
  rw [Row.defect, ha, hf t ht, (L.hasFDerivAt.comp _ hd).fderiv, ← ContinuousLinearMap.comp_sub]
  exact (L.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

variable [CompleteSpace E] [CompleteSpace F] {l : Filter ι}
    {Y : ι → FormalMultilinearSeries ℝ E T} {q : ι → FormalMultilinearSeries ℝ E F}
    {g : ι → FormalMultilinearSeries ℝ E E} {w L : ι → ℝ} {P : ι → Flow E U}
    {p : FormalMultilinearSeries ℝ T (E →L[ℝ] F)}
    {b : FormalMultilinearSeries ℝ T (E →L[ℝ] E)} {a : T} {R R' : ℝ≥0∞}

/-- The two formal differential constraints force the joint pointwise
error bound used in the comparison of the two trajectories. -/
theorem defect_of_coefficients (hW : HasFPowerSeriesOnBall W p a R)
    (hD : HasFPowerSeriesOnBall D b a R') (hY : BoundedCoeff l Y)
    (hu : Tendsto (fun i => origin (Y i)) l (𝓝 a)) (hg : BoundedCoeff l g)
    (hm : Multiple l w (fun i => (q i).derivSeries - substitute p a (Y i)) g)
    (hm' : Multiple l w (fun i => (g i).derivSeries - substitute b a (Y i)) g)
    (hw : Tendsto w l (𝓝 0)) (hz : Tendsto (fun i => (P i).drift.actual 0) l (𝓝 0))
    (hL : Tendsto L l (𝓝 0)) (hc : ∀ᶠ i in l, Curve (P i).v (P i).velocity (L i))
    (he : ∀ᶠ i in l, Evaluation (P i) (k+1) (Y i) (q i) (g i) W D) :
    ∃ C > (0 : ℝ), ∀ᶠ i in l, ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      ((P i).table r).defect (P i).v t + (P i).drift.defect (P i).v t ≤
        C * (‖(P i).drift.actual ((P i).v t)‖ + ‖(P i).v t‖ ^ (k+1) + w i ^ 2) := by
  have hz' : Tendsto (fun i => (g i).partialSum (k+2) 0) l (𝓝 0) :=
    hz.congr' (he.mono fun _ h => congrFun h.drift 0)
  obtain ⟨C, hC, r, hr, hu'⟩ := uniform_defect hW hY hu hm hg hw hz'
  obtain ⟨B, hB, s, hs, hv⟩ := uniform_defect hD hY hu hm' hg hw hz'
  refine ⟨C+B, add_pos hC hB, ?_⟩
  filter_upwards [hu', hv, hc, he, hL.eventually_lt_const hr, hL.eventually_lt_const hs]
    with i hi hj hc' he' hi' hj' η hη t ht
  simp only [Row.defect, he'.drift, he'.last t ht, add_mul]
  exact add_le_add ((he'.project hη ht).trans (hi _ ((hc'.bound ht).trans_lt hi')))
    (hj _ ((hc'.bound ht).trans_lt hj'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
