module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Angle

/-! Both unit-time equations pass to every charge component.
We use the adjoint first to agree with the orientation of the slit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block

open Filter Function
open Selection.Threshold (Fiber)
open Mixing (Order PositivePlane)
open Signed (Label Sector)
open Delete.Exterior (Motion)
open ContinuousLinearMap (adjoint)

variable {ι Γ : Type*} [AddCommGroup Γ] {u : Ultrafilter ι} {P : Fiber} [CompleteSpace P.E]
  {A : Frame P (u : Filter ι)} (H : Sector P Γ) (ha : PositivePlane A)
  (ho : ∀ k, Order P (H.charge k)) {Ω v : P.E} {G : Motion P}
  (he : ∀ k, H.adjoint k = H.charge (opposite k))
  (hc : ∀ k, G.Charge (H.charge k) (H.adjoint k))

include he hc

theorem commute (k : Label Γ) (x : P.E) :
    G.H (P.project (H.charge k) x) = P.project (H.charge k) (G.H x) := by
  simpa only [he,twice] using (hc (opposite k)).time x

include ha ho

theorem unit (k : Label Γ) (hΩ : Ω ∈ P.magnetic) {X : P.E →L[ℝ] P.E}
    (hx : G.H (adjoint X Ω) = G.terminal 1 v) (hy : G.H (X Ω) = G.terminal 1 (G.J v)) :
    let T := (angle H ha ho).select k.val X
    G.H (adjoint T Ω) = G.terminal 1 (P.project (H.charge k) v) ∧
    G.H (T Ω) = G.terminal 1 (G.J (P.project (H.charge k) v)) := by
  have hz := vacuum H ha ho hΩ
  constructor
  · rw [Grading.adjoint_vacuum _ _ _ hz,charge,commute H he hc,hx,(hc k).commute one_pos]
  · rw [Grading.vacuum _ _ _ hz,show -k.val = (opposite k).val from rfl,charge,
      commute H he hc,hy,(hc k).flip,he,(hc (opposite k)).commute one_pos]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block
end
