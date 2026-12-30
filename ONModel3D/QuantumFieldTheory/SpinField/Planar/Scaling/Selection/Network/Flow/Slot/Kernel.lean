module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Inverse
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic.Positivity

/-! The local Laurent kernel on normal measures. Reading one coefficient is a bounded linear operation. All nonnegative coefficients share a single analytic neighborhood and a single exponential bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open MeasureTheory Filter BoundedContinuousFunction
open scoped Topology

section

variable {E G H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem analytic_comp {f : X → E →L[ℝ] G} {g : X → G →L[ℝ] H}
    (hg : AnalyticAt ℝ g x) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => (g y).comp (f y)) x :=
  ((ContinuousLinearMap.compL ℝ E G H).analyticAt_bilinear _).comp (hg.prod hf)

/-- Extract a Laurent coefficient, removing the spectral radius. -/
def extract (γ : ℝ) (n : ℕ) : (Line E →L[ℝ] Line G) →L[ℝ] E →L[ℝ] G :=
  (γ⁻¹)^n • ((ContinuousLinearMap.compL ℝ E (Line G) G (evalCLM ℝ (n:ℤ))).comp
    ((ContinuousLinearMap.compL ℝ E (Line E) (Line G)).flip Line.atom))

theorem extract_apply (γ : ℝ) (n : ℕ) (T : Line E →L[ℝ] Line G) (x : E) :
    extract γ n T x = (γ⁻¹)^n • T (Line.atom x) n := rfl

set_option maxHeartbeats 600000 in
theorem extract_le {γ : ℝ} (hγ : 0 < γ) (n : ℕ) (T : Line E →L[ℝ] Line G) :
    ‖extract γ n T‖ ≤ ‖T‖ * (γ⁻¹)^n := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [extract_apply,norm_smul_of_nonneg (by positivity),mul_comm ‖T‖,mul_assoc]
  have ha : ‖Line.atom x‖ ≤ ‖x‖ :=
    (((Line.atom : E →L[ℝ] Line E).le_of_opNorm_le Line.atom_norm x).trans_eq (one_mul _))
  have ht : ‖T (Line.atom x)‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm_of_le ha
  exact mul_le_mul_of_nonneg_left (((T (Line.atom x)).norm_coe_le_norm (n:ℤ)).trans ht)
    (by positivity)

end

namespace Room

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} (h : Room F u η γ) (p : Placement F u) (o : F.Tables)

/-- The generating operator of the inner chain, including the term of
degree zero and the correction via the finite matrix. -/
def kernel (x : Table.Map F.Tone) : Line (Mass F u) →L[ℝ] Line (Mass F u) :=
  1 + h.positive + h.positive.comp ((Line.move 0 (p.column η)).comp
    ((inverse o η γ x).comp ((Line.move 0 (outer h.fit.one h.upper η o x)).comp h.positive)))

/-- The part of a compressed local insertion above the low spectral window. -/
def residual (n : ℕ) (x : Table.Map F.Tone) : Mass F u →L[ℝ] Mass F u :=
  extract γ n (h.kernel p o x)

theorem kernel_analytic {x : Table.Map F.Tone} (hi : AnalyticAt ℝ (inverse o η γ) x) :
    AnalyticAt ℝ (h.kernel p o) x := by
  have hy := outer_analytic h.fit.one h.upper η o x
  have hm := ((Line.move (E := Mass F u) (F := κ → ℝ) 0).analyticAt _).comp hy
  exact analyticAt_const.add (analytic_comp analyticAt_const (analytic_comp analyticAt_const
    (analytic_comp hi (analytic_comp hm analyticAt_const))))

theorem residual_analytic
    (hu : IsUnit (denominator F γ (ladders o η (F.slice o η.width)))) (n : ℕ) :
    AnalyticAt ℝ (h.residual p o n) (F.slice o η.width) :=
  ((extract (E := Mass F u) (G := Mass F u) γ n).analyticAt _).comp
    (h.kernel_analytic p o (inverse_at η hu))

theorem uniform (hi : AnalyticAt ℝ (inverse o η γ) (F.slice o η.width)) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ x ∈ Metric.ball (F.slice o η.width) ρ, ∀ n : ℕ,
      AnalyticAt ℝ (h.residual p o n) x ∧ ‖h.residual p o n x‖ ≤ C * (γ⁻¹)^n := by
  have ha := h.kernel_analytic p o hi
  let C := ‖h.kernel p o (F.slice o η.width)‖ + 1
  have hc := ha.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ρ,hρ,hb⟩ := Metric.eventually_nhds_iff_ball.mp (ha.eventually_analyticAt.and hc)
  refine ⟨ρ,C,hρ,by unfold C; positivity,fun x hx n => ?_⟩
  obtain ⟨han,hle⟩ := hb x hx
  refine ⟨((extract (E := Mass F u) (G := Mass F u) γ n).analyticAt _).comp han,?_⟩
  exact (extract_le h.radius _ _).trans (mul_le_mul_of_nonneg_right hle.le
    (pow_nonneg (inv_nonneg.mpr h.radius.le) _))

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
