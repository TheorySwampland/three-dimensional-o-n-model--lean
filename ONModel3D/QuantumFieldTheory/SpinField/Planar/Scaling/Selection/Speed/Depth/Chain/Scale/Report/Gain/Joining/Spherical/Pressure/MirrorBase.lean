module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Tuned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality.Background

/-! The reflected background solves the same constrained system in
the same ball. Uniqueness gives the exact pairing of coefficients. -/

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

open Locality (Transport)

structure Reflected (pair : Fin n → Fin n) (U : Transport D D) : Prop where
  low : ∀ c, ‖U.low 0 c‖ ≤ ‖c‖
  state : ∀ i y, ‖U.field i y‖ ≤ ‖y‖
  input : ∀ c, ‖c‖ ≤ s → U.field 0 (q.U c) = q.U (U.low 0 c)
  layer : ∀ (j : Fin N) y, ‖y‖ ≤ s →
    U.field j.succ (q.T j y) = q.T j (U.field j.castSucc y)
  reading : ∀ c i, h.read (q.input (U.low 0 c)) (pair i) = h.read (q.input c) i

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]
    {pair : Fin n → Fin n} {U : Transport D D}

theorem reflect (hs : Stable D (a.ρ^2) C)
    (k : Response.Margin C P.C a.r (a.ρ^2) s δ e) (hr : q.Reflected pair U)
    (hg : Response.Background D q.U q.T c x)
    (hc : ‖c‖ ≤ s) (hx : ∀ i, ‖x i‖ ≤ (a.ρ^2)^i.val*s) :
    ∀ i, h.read (q.input c) (pair i) = h.read (q.input c) i := by
  have hm := U.background hg (U' := q.U) (T' := q.T) (hr.input c hc)
    fun j => hr.layer j _ (small k.radius.le hx j.castSucc)
  have he (i) : ‖x i‖ ≤ ‖a.ρ^2‖^i.val * s := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx i
  have hi := Locality.equal hs k.nonneg k.inverse (q.input_error k) (q.step_error k)
    hm ((hr.low c).trans hc) (fun i => (hr.state i _).trans (he i)) hg hc he
  intro i
  exact (congrArg (fun z => h.read (q.input z) (pair i)) hi.1.symm).trans (hr.reading c i)

end Neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
