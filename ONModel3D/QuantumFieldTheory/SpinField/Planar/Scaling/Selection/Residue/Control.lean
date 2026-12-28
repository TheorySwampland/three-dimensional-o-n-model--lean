module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Path
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Derivative
import Mathlib.Tactic.Positivity

/-! Input from the moving polynomials and their control fields. The
table bound required in the comparison is uniform in the weight. It
follows by projection from a single polynomial in the reserve space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Selection.Path Set

variable {ι σ H E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : ℝ → Type*} [∀ η, NormedAddCommGroup (T η)] [∀ η, NormedSpace ℝ (T η)]
    {P : Flow E T} {k : ℕ} {L C M w B : ℝ}

/-- The polynomial truncation error and the two Lipschitz estimates
for the fields are the actual-layer inputs still needed on a path. -/
structure FieldControl (P : Flow E T) (k : ℕ) (C w : ℝ) : Prop where
  defect : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    (P.table η).defect P.v t + P.drift.defect P.v t ≤
      C * (‖P.drift.actual (P.v t)‖ + ‖P.v t‖ ^ k + w ^ 2)
  loss : ∀ η ∈ Ioc (0 : ℝ) 1, ∀ s ∈ Ioo 0 η, ∀ t ∈ Icc (0 : ℝ) 1,
    ‖(P.table η).field t - (P.table η).fixed t‖ ≤ C / (η - s) * (P.table s).gap P.v t
  last : ∀ t ∈ Icc (0 : ℝ) 1,
    ‖P.drift.field t - P.drift.fixed t‖ ≤ C * (P.table 1).gap P.v t

theorem FieldControl.mono (h : FieldControl P k B w) (hc : B ≤ C) : FieldControl P k C w := by
  refine ⟨fun η hη t ht => (h.defect η hη t ht).trans ?_,
    fun η hη s hs t ht => (h.loss η hη s hs t ht).trans ?_,
    fun t ht => (h.last t ht).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hc (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hc (sub_nonneg.mpr hs.2.le)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)

variable {Y : FormalMultilinearSeries ℝ E V} {g : FormalMultilinearSeries ℝ E E}
    {Z : V} {v : E}

theorem moving (hp : Meet.OnPath P k Y g Z v) (hc : Curve P.v P.velocity L) :
    Differentiable ℝ P.drift.actual ∧
    (∀ η ∈ Ioc (0 : ℝ) 1, Differentiable ℝ (P.table η).actual) ∧
    ∃ D : ℝ, ∀ η ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ‖(P.table η).actual (P.v t)‖ ≤ D := by
  have hd : Differentiable ℝ (Y.partialSum (k+1)) := fun x =>
    (derivative_partialSum Y k x).differentiableAt
  refine ⟨?_, ?_, ?_⟩
  · rw [hp.drift]
    exact fun x => (derivative_partialSum g k x).differentiableAt
  · intro η hη
    obtain ⟨R, _, he, _⟩ := hp.project η hη
    rw [he]
    exact R.differentiable.comp hd
  have hv : ContinuousOn P.v (Icc (0 : ℝ) 1) := fun t ht =>
    (hc.deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hd.continuous.comp_continuousOn hv)
  refine ⟨D, fun η hη t ht => ?_⟩
  obtain ⟨R, hr, he, _⟩ := hp.project η hη
  rw [he, Function.comp_apply]
  exact (R.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (hD t ht))

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Fintype ι] [DecidableEq ι] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {F : Frame ι X E T} {l : Filter σ} [l.NeBot] {h : (ι → ℝ) → H}
    {α : ι →₀ ℕ} {y : ι → ℝ} {i : ι} {r K : ℝ} {A : Moving E T}

theorem Regular.bounds (R : Regular l F h α r K) (hy : ‖y‖ ≤ r) (hi : 0 < α i)
    (hp : Meet.OnPath (F.flow A y i) k Y g Z v)
    (hc : FieldControl (F.flow A y i) k B w)
    (hm : ∀ η ∈ Ioc (0 : ℝ) 1, ((F.flow A y i).table η).gap (F.flow A y i).v 0 +
      ‖A.g ((F.flow A y i).v 0)‖ ≤ M * (‖(F.flow A y i).v 0‖ ^ (k+1) + w ^ 2))
    (hb : B ≤ C) (hm' : M ≤ C) (hk : K ^ 2 ≤ C) (hj : ‖F.J‖ * (K * K ^ 2) ≤ C) :
    (F.flow A y i).Bounds k C w ‖h y‖ (K * |y i|) (K ^ 2 * ‖y‖) := by
  have hv := curve R.control R.derivative hy i
  obtain ⟨hg, hd, D, hD⟩ := moving hp hv
  obtain ⟨he, he'⟩ := R.errors A hy hi
  have hc' := hc.mono hb
  refine ⟨hv, along A.D R.control R.drift R.feedback hy (fun _ _ => hg _), ?_,
    ⟨D + K, ?_⟩, R.zero hy hi, ?_, ?_, ?_, he', hc'.defect, hc'.loss, hc'.last⟩
  · intro η hη
    exact along (A.W η) R.control (R.table η hη) (R.response η hη) hy
      (fun _ _ => hd η hη _)
  · intro η hη t ht
    exact add_le_add (hD η hη t ht) (R.bound η hη _ ((axis_norm y i ht).trans hy))
  · intro t ht
    exact (R.reference hy hi ht).trans (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
  · intro η hη
    exact (hm η hη).trans (mul_le_mul_of_nonneg_right hm' (by positivity))
  intro η hη
  exact (he η hη).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
