module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Row

/-! Calibrate both legs of the lattice table using one clock and one
frame. The resulting disk retains its adjoint plane measurement and
all additional tests on that same signed realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

open Selection.Threshold (Fiber)
open Mixing (Resolution)
open Positive.Cross (Frame Measurements Requirement Reads terminal)
open Delete.Exterior (PlaneTest)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ ψ : P.Charge}
  {C : ℝ → Frame P l} {x y : Resolution P} {D E : P.E →L[ℝ] P.E}
  {R : Requirement P l N}

/-- Keep the ground test, the adjoint operator, and any other
readings required on the same table. -/
structure Readings (C : ℝ → Frame P l) (χ : P.Charge) (x y : Resolution P)
    (D E : P.E →L[ℝ] P.E) (R : Requirement P l N) (j : ℕ)
    (b : Board l N (Axial.width j)) (F : P.E →L[ℝ] P.E) : Prop where
  reads : Reads (fun m => C ((2:ℝ)^m)) χ x D j b
  fixed : F = E
  back : PlaneTest C b (b.conjugate b.signed) y F
  forward : PlaneTest C b b.signed x D
  bound : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ 1
  first : Measurements C b b.signed x D
  second : Measurements C b (b.conjugate b.signed) y F
  extra : R j b F

def Retained (C : ℝ → Frame P l) (χ : P.Charge) (x y : Resolution P)
    (D E : P.E →L[ℝ] P.E) (R : Requirement P l N) : Requirement P l N :=
  Readings C χ x y D E R

theorem scale_of_terminal (ht : terminal χ D = P.ground χ) :
    (2:ℝ) ^ (P.bottom χ) * ‖D (P.ground χ)‖ = 1 := by
  have he := congrArg norm ht
  rwa [terminal,norm_smul,Real.norm_of_nonneg
    (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _).le,P.unit] at he

theorem of_tables (hn : Tendsto N l atTop)
    (hx : P.project χ (x.state 0) = x.state 0) (hy : P.project ψ (y.state 0) = y.state 0)
    (hp : x.state 0 ∈ P.positive) (hz : x.state 0 ≠ 0)
    (ht : terminal χ D = P.ground χ)
    (hm : ∀ᶠ j in atTop, ∃ t : Table l N (Axial.width j),
      Measurements C t.board t.board.signed x D ∧
      Measurements C t.board (t.board.conjugate t.board.signed) y E ∧ R j t.board E) :
    ∃ A : AdjointDisk P χ ψ l N, A.x = x ∧ A.y = y ∧ A.D = D ∧
      Cross.Holds A (Retained C χ A.x A.y A.D E R) := by
  have h : ∀ᶠ j in atTop, ∃ b : Board l N (Axial.width j),
      b.Resolves b.signed x D ∧ b.Resolves (b.conjugate b.signed) y E ∧
      Retained C χ x y D E R j b E := by
    filter_upwards [hm] with j hj
    obtain ⟨t,hf,hg,hr⟩ := hj
    have hi : ∀ᶠ i in l, Isometry (Cross.image (t.board.rep i)) := .of_forall t.isometry
    have ha := Axial.width_pos j
    have hb := Cross.conjugate_bound t.board
    exact ⟨t.board,hf.resolves hn ha t.bound (Cross.signed_bound t.board),
      hg.resolves hn ha t.bound hb,⟨hf.reads hn t.bound hi ht,rfl,
      hg.planeTest hn ha t.bound hb hi,
      hf.planeTest hn ha t.bound (Cross.signed_bound t.board) hi,t.bound,hf,hg,hr⟩⟩
  refine ⟨⟨x,y,D,hx,hy,hp,hz,scale_of_terminal ht,?_⟩,rfl,rfl,rfl,?_⟩
  · filter_upwards [h] with j hj
    obtain ⟨b,hf,hg,_⟩ := hj
    exact ⟨b,hf,E,hg⟩
  · filter_upwards [h] with j hj
    obtain ⟨b,hf,hg,hr⟩ := hj
    exact ⟨b,E,hf,hg,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
