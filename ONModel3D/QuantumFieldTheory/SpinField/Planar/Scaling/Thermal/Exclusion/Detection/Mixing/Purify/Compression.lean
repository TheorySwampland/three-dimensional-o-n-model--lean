module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Saturation

/-! A one-vector purification bound for the local contraction
orbit. The exterior projection is selected by the residual of the
nearest point. There are no dimensional or cyclicity assumptions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {A : StarSubalgebra ℝ (E →L[ℝ] E)} {U V : E →L[ℝ] E} {t : ℝ}
    {x y z Ω : E}
variable {B ε : ℝ}

/-- Compare a target vector to the reference on the exterior factor.
Only upper bounds on orthogonal projections are tested. -/
def Comparison (A : StarSubalgebra ℝ (E →L[ℝ] E)) (Ω y : E) (B : ℝ) : Prop :=
  ∀ P : E →L[ℝ] E, IsStarProjection P → ‖P‖ ≤ 1 → (∀ U ∈ A, Commute P U) →
    ⟪P y,y⟫_ℝ ≤ ⟪P Ω,Ω⟫_ℝ + B

theorem Supports.gap (h : Supports A Ω (y-x) x) (hx : x ∈ closure (disk A Ω)) :
    ‖y-x‖^2 + ‖projection A (y-x) Ω‖^2 ≤ ‖projection A (y-x) y‖^2 := by
  let z := y-x
  have he : ⟪projection A z z,x⟫_ℝ = ⟪z,projection A z x⟫_ℝ :=
    (sector A z).inner_starProjection_left_eq_right z x
  rw [fixed] at he
  have hh : projection A z y = z + projection A z x := by
    calc
      _ = projection A z (z+x) := congrArg _ (sub_add_cancel y x).symm
      _ = _ := by rw [map_add,fixed]
  change ‖z‖^2 + ‖projection A z Ω‖^2 ≤ ‖projection A z y‖^2
  rw [hh,norm_add_sq_real,← he]
  change Supports A Ω z x at h
  linarith only [h.nonneg,h.saturates hx]

theorem Comparison.close (h : Comparison A Ω y B) :
    ∃ x ∈ closure (disk A Ω), ‖y-x‖^2 ≤ B := by
  obtain ⟨x,hx,hs⟩ := nearest A Ω y
  have hc (U) (hU : U ∈ A) : Commute (projection A (y-x)) U :=
    ContinuousLinearMap.ext (commute hU (y-x))
  have hh := h _ (isStarProjection_starProjection (U := sector A (y-x)))
    (sector A (y-x)).starProjection_norm_le hc
  change ⟪projection A (y-x) y,y⟫_ℝ ≤ ⟪projection A (y-x) Ω,Ω⟫_ℝ + B at hh
  rw [measure,measure] at hh
  exact ⟨x,hx,by linarith only [hh,hs.gap hx]⟩

theorem Comparison.compress (h : Comparison A Ω y B) (he : 0 < ε) (hb : B < ε^2) :
    ∃ U ∈ A, ‖U‖ ≤ 1 ∧ ‖y-U Ω‖ < ε := by
  obtain ⟨x,hx,hs⟩ := h.close
  have hl := (sq_lt_sq₀ (norm_nonneg _) he.le).mp (hs.trans_lt hb)
  have hh : ContinuousAt (fun v => ‖y-v‖) x := by fun_prop
  obtain ⟨_,⟨U,hU,hu,rfl⟩,hv⟩ := (mem_closure_iff_frequently.mp hx |>.and_eventually
    (hh.eventually_lt_const hl)).exists
  exact ⟨U,hU,hu,hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
