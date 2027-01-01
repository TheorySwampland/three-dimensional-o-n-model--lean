module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.MirrorBase

/-! Solve before selecting the mesh layout. The paired small
coefficients can now be used to build its actual half-space split. -/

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

variable [∀ i, CompleteSpace (V i)] [∀ i, CompleteSpace (E i)]
    {pair : Fin n → Fin n} {U : Transport D D}

theorem adjust (hs : Stable D (a.ρ^2) C) (k : Response.Margin C P.C a.r (a.ρ^2) s δ e)
    (hr : q.Reflected pair U) (hp : s ≤ P.C) (hu : P.C*s ≤ 1)
    (hh : 0 ≤ H) (hm : H*s ≤ A)
    (ha : ∀ c i j, |h.read (q.input c) i j| ≤ H*‖c‖) :
    ∃ b B, Tuned h b B ∧ ‖b‖ ≤ s ∧
      (∀ i ≤ N, ‖B i‖ ≤ (a.ρ^2)^i * s) ∧
      (∀ i, h.read b (pair i) = h.read b i) ∧ ∀ i j, |h.read b i j| ≤ A := by
  obtain ⟨c,x,hg,hc,hx⟩ := q.solve hs k
  refine ⟨q.input c,q.extend x,q.tuned k.radius.le k.domain hp hu hg hc hx,
    (q.bound c).trans hc,?_,q.reflect hs k hr hg hc hx,fun i j =>
      (ha c i j).trans ((mul_le_mul_of_nonneg_left hc hh).trans hm)⟩
  intro i hi
  let j : Fin (N+1) := ⟨i,Nat.lt_succ_of_le hi⟩
  change ‖q.extend x j.val‖ ≤ _
  rw [q.at_level,q.isometry]
  exact hx j

end Neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
