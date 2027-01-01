module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Solve

/-! The zero-source solution, in the original variables, is the
background against which the magnetic experiment is compared. -/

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
    {c : E 0} {x : ∀ i, V i}

omit [∀ i, NormedSpace ℝ (V i)] in
theorem small (hs : 0 ≤ s) (hx : ∀ i, ‖x i‖ ≤ (a.ρ^2)^i.val*s) (i : Fin (N+1)) :
    ‖x i‖ ≤ s :=
  (hx i).trans (mul_le_of_le_one_left hs (pow_le_one₀ (sq_nonneg _)
    (pow_le_one₀ a.bounds.decay a.bounds.bounded)))

theorem tuned (hs : 0 ≤ s) (hr : s ≤ a.r) (hp : s ≤ P.C) (hu : P.C*s ≤ 1)
    (hg : Response.Background D q.U q.T c x)
    (hc : ‖c‖ ≤ s) (hx : ∀ i, ‖x i‖ ≤ (a.ρ^2)^i.val*s) :
    Tuned h (q.input c) (q.extend x) := by
  refine ⟨q.fixed _,((q.bound c).trans hc).trans hr,?_,?_,?_⟩
  · change _ = q.extend x (0 : Fin (N+1)).val
    rw [q.at_level,hg.initial,q.initial _ hc]
  · intro j hj
    let i : Fin N := ⟨j,hj⟩
    change q.extend x i.succ.val = w.T i.val (q.extend x i.castSucc.val)
    rw [q.at_level,q.at_level,hg.layer,q.layer i _ (small hs hx i.castSucc)]
  intro j hj
  let i : Fin (N+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have hl := small hs hx i
  have hb : ‖q.extend x j‖ = ‖x i‖ := by
    change ‖q.extend x i.val‖ = _
    rw [q.at_level,q.isometry]
  rw [hb,mul_comm P.C ((a.ρ^2)^j)]
  exact ⟨hl.trans hr,(mul_le_mul_of_nonneg_left hl (hs.trans hp)).trans hu,
    (hx i).trans (mul_le_mul_of_nonneg_left hp (pow_nonneg (sq_nonneg _) _))⟩

end Neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
