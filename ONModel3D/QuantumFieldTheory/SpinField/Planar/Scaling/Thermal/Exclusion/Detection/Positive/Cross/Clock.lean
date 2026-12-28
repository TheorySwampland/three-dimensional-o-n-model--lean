module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Alignment

/-! A single integer time per dyadic scale suffices for the signed
norms and for the terminal matrix coefficient on either leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution)
open Selection.Threshold (Fiber)
open Delete.Exterior (PlaneTest)

variable {ι : Type*} {l : Filter ι} {N u : ι → ℕ} {a B : ℝ}
  {b : Board l N a} {F : b.Action} {P : Fiber}
  {C : ℝ → Frame P l} {x : Resolution P} {D : P.E →L[ℝ] P.E}

def time (a : ℝ) (k : ℕ) := (2:ℝ)^(k+3) * a

def clock (N : ι → ℕ) (a : ℝ) (k : ℕ) (i : ι) := ⌊time a k * N i⌋₊

theorem time_pos (ha : 0 < a) (k : ℕ) : 0 < time a k := by unfold time; positivity

theorem clock_limit (hn : Tendsto N l atTop) (ha : 0 < a) (k : ℕ) :
    Tendsto (fun i => (clock N a k i : ℝ) / N i) l (𝓝 (time a k)) :=
  (tendsto_nat_floor_mul_div_atTop (time_pos ha k).le).comp
    (tendsto_natCast_atTop_atTop.comp hn)

theorem signed_bound (b : Board l N a) : ∀ᶠ i in l, ‖b.signed i‖ ≤ 1 :=
  .of_forall fun i => (b.Y i).norm_pull _

theorem conjugate_bound (b : Board l N a) :
    ∀ᶠ i in l, ‖b.conjugate b.signed i‖ ≤ 1 :=
  (signed_bound b).mono fun _ hi => (LinearIsometryEquiv.norm_map _ _).trans_le hi

structure Measurements (C : ℝ → Frame P l) (b : Board l N a) (F : b.Action)
    (x : Resolution P) (D : P.E →L[ℝ] P.E) : Prop where
  contract : ‖D‖ ≤ 1
  norm : ∀ k, Tendsto (fun i => ‖vector b F i (clock N a k i)‖) l (𝓝 ‖D (x.state (k+3))‖)
  weak : ∀ k, Tendsto (fun i => ⟪vector b F i (clock N a k i),
    (C (time a k)).lift i (D (x.state (k+3)))⟫_ℝ) l (𝓝 (‖D (x.state (k+3))‖^2))

namespace Measurements

variable (h : Measurements C b F x D) (hn : Tendsto N l atTop) (ha : 0 < a)
  (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B) (hf : ∀ᶠ i in l, ‖F i‖ ≤ 1)

include h hn ha hb hf

theorem resolves : b.Resolves F x D := by
  refine ⟨h.contract,fun k u hu => ?_⟩
  have hs := vector_stable hn (time_pos ha k) (clock_limit hn ha k) hu hb hf
  refine (h.norm k).congr_dist (squeeze_zero (fun _ => dist_nonneg) ?_ hs)
  intro i
  rw [← vector_norm,Real.dist_eq,dist_eq_norm]
  exact abs_norm_sub_norm_le ..

theorem planeTest (hi : ∀ᶠ i in l, Isometry (image (b.rep i))) :
    PlaneTest C b F x D := by
  refine ⟨hi,fun k u hu => ?_⟩
  have hs := vector_stable hn (time_pos ha k) hu (clock_limit hn ha k) hb hf
  exact inner_move (h.weak k) hs ((C (time a k)).norm _)

end Measurements

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
