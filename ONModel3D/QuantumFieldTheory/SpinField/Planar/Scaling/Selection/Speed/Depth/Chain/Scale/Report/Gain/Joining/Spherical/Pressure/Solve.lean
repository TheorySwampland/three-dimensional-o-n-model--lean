module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Neutral

/-! The source-free trajectory is small on every level, with a
radius chosen before the number of levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure

open Reference Reference.Tuning Filter Finset Real
open scoped Topology Classical
open Critical
variable {I X : Type} [Fintype I] [MetricSpace X] {a : Schedule} {R : Mesh I X}
    {d τ : ℝ} {N : ℕ} {Q : FieldLaw 2} {M : SpinTest 2 → ℝ}
    {p : Seminorm ℝ (SpinTest 2)}

open Reference.Intermediate (stop)
variable {P : Prefix a} {W : ℕ → Type*}
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Tower W N a.r P.C a.L}
    {b : F} {B : ∀ i, W i} {K C H δ A : ℝ}

open Reference.Boundary
variable {V E : Fin (N+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {D : Chain ℝ V E} {s e : ℝ}
    {n : ℕ} {G : Observation.Grid n I} {h : Micro F w G Q}

namespace Neutral
variable (q : Neutral h D s e)

theorem input_error (k : Response.Margin C P.C a.r (a.ρ^2) s δ e) (x : E 0) (hx : ‖x‖ ≤ s) (y : E 0) (hy : ‖y‖ ≤ s) :
      ‖q.U x - D.B 0 x - (q.U y - D.B 0 y)‖ ≤ δ * ‖x-y‖ :=
    (residual h.regular k.domain q.bound (q.isometry 0) q.initial q.change hx hy).trans
      (mul_le_mul_of_nonneg_right k.input (norm_nonneg _))

theorem step_error (k : Response.Margin C P.C a.r (a.ρ^2) s δ e) (j : Fin N) (x : V j.castSucc) (hx : ‖x‖ ≤ s)
      (y : V j.castSucc) (hy : ‖y‖ ≤ s) :
      ‖q.T j x - D.A j x - (q.T j y - D.A j y)‖ ≤ ‖a.ρ^2‖ * δ * ‖x-y‖ := by
    have hd : differenceNorm ((w.D j.val 0).comp (q.state j.castSucc))
        ((q.state j.succ).comp (D.A j)) ≤ 0 := by rw [q.step,differenceNorm,sub_self,norm_zero]
    have hl := residual (w.regular j.val j.isLt) k.domain
      (fun x => (q.isometry j.castSucc x).le) (q.isometry j.succ) (q.layer j) hd hx hy
    rw [add_zero] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right k.layer (norm_nonneg _))

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]

theorem solve (hs : Stable D (a.ρ^2) C) (k : Response.Margin C P.C a.r (a.ρ^2) s δ e) :
    ∃ c x, Response.Background D q.U q.T c x ∧ ‖c‖ ≤ s ∧
      ∀ i, ‖x i‖ ≤ (a.ρ^2)^i.val * s := by
  have he := (mul_le_mul_of_nonneg_left (q.origin k.radius.le) hs.budget_nonneg).trans k.start
  obtain ⟨c,x,hx,hc,hb⟩ := Response.background hs q.U q.T k.radius.le k.nonneg
    k.inverse he (q.normalized k.radius.le) (q.input_error k) (q.step_error k)
  refine ⟨c,x,hx,hc.trans (min_le_left _ _),fun i => ?_⟩
  have hv := (hb i).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (pow_nonneg (norm_nonneg _) _))
  rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg a.ρ)] at hv

end Neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
