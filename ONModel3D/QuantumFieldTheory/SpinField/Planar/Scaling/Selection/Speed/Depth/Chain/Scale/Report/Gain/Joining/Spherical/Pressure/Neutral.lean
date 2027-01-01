module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Micro
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Residual

/-! Restrict the true transfer maps to the even sector. The
zero-source change appears only at the microscopic end. -/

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

structure Neutral (h : Micro F w G Q) (D : Chain ℝ V E) (s e : ℝ) where
  input : E 0 →L[ℝ] F
  state : ∀ i, V i →L[ℝ] W i.val
  bound : ∀ x, ‖input x‖ ≤ ‖x‖
  fixed : ∀ x, h.sign (input x) = input x
  isometry : ∀ i x, ‖state i x‖ = ‖x‖
  U : E 0 → V 0
  T : ∀ j : Fin N, V j.castSucc → V j.succ
  initial : ∀ x, ‖x‖ ≤ s → state 0 (U x) = h.U (input x)
  layer : ∀ (j : Fin N) x, ‖x‖ ≤ s → state j.succ (T j x) = w.T j.val (state j.castSucc x)
  start : ‖h.U 0‖ ≤ e
  change : differenceNorm ((h.D 0).comp input) ((state 0).comp (D.B 0)) ≤ e
  step : ∀ j : Fin N, (w.D j.val 0).comp (state j.castSucc) = (state j.succ).comp (D.A j)

namespace Neutral

variable (q : Neutral h D s e)

def extend (x : ∀ i, V i) (j : ℕ) : W j :=
  if h : j ≤ N then q.state ⟨j,Nat.lt_succ_of_le h⟩ (x ⟨j,Nat.lt_succ_of_le h⟩) else 0

theorem at_level (x : ∀ i, V i) (i : Fin (N+1)) : q.extend x i.val = q.state i (x i) := by
  rw [extend,dite_eq_left (Nat.le_of_lt_succ i.isLt)]

theorem normalized (hs : 0 ≤ s) (i : Fin N) : q.T i 0 = 0 := by
  apply norm_eq_zero.mp
  rw [← q.isometry i.succ,q.layer i 0 (by simpa using hs),map_zero,
    w.normalized i.val i.isLt,norm_zero]

theorem origin (hs : 0 ≤ s) : ‖q.U 0‖ ≤ e := by
  rw [← q.isometry 0,q.initial 0 (by simpa using hs),map_zero]
  exact q.start

end Neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
