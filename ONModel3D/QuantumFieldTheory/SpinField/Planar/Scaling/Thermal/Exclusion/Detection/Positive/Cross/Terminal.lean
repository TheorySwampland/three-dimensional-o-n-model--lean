module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Clock
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Dual

/-! A single measurement of the signed state supplies all scalar
tests at the same physical distance, in particular the ground test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution)
open Selection.Threshold (Fiber)
open Delete.Exterior (PlaneTest)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {j : ℕ} {B : ℝ}
  {b : Board l N (Axial.width j)} {P : Fiber} {χ : P.Charge}
  {C : ℝ → Frame P l} {x : Resolution P} {D : P.E →L[ℝ] P.E}

theorem axial (hn : Tendsto N l atTop) (hr : b.Resolves b.signed x D)
    (hp : PlaneTest C b b.signed x D) (m : ℕ) (hm : 3 ≤ m+j) (v : P.E) :
    Tendsto (fun i => ⟪vector b b.signed i (2^m * N i),(C ((2:ℝ)^m)).lift i v⟫_ℝ)
      l (𝓝 ⟪D (x.state (m+j)),v⟫_ℝ) := by
  have ht := Board.ratio hn m j hm
  have hc := hr.2 _ _ ht
  have hw := hp.weak _ _ ht
  rw [Nat.sub_add_cancel hm] at hc hw
  have he : (2:ℝ)^(m+j) * Axial.width j = (2:ℝ)^m := by
    rw [pow_add,Axial.width,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  rw [he] at hw
  let A := C ((2:ℝ)^m)
  have hu : Tendsto (fun i => ‖vector b b.signed i (2^m*N i)‖) l
      (𝓝 ‖D (x.state (m+j))‖) :=
    hc.congr fun _ => (vector_norm _ _).symm
  exact inner_move (A.product _ v) (A.strong _ hu hw) (A.norm v)

theorem reads (hn : Tendsto N l atTop) (hr : b.Resolves b.signed x D)
    (hp : PlaneTest C b b.signed x D) (ht : terminal χ D = P.ground χ) :
    Reads (fun m => C ((2:ℝ)^m)) χ x D j b := by
  refine ⟨hp.isometry,fun m hm => ?_⟩
  rw [ht]
  exact axial hn hr hp m hm (P.ground χ)

theorem Measurements.reads (h : Measurements C b b.signed x D)
    (hn : Tendsto N l atTop) (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B)
    (hi : ∀ᶠ i in l, Isometry (image (b.rep i))) (ht : terminal χ D = P.ground χ) :
    Reads (fun m => C ((2:ℝ)^m)) χ x D j b :=
  Cross.reads hn (h.resolves hn (Axial.width_pos j) hb (signed_bound b))
    (h.planeTest hn (Axial.width_pos j) hb (signed_bound b) hi) ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
