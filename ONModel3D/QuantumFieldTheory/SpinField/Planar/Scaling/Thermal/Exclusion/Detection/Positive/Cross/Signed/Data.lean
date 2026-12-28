module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Adjoint

/-! A signed disk and its physical adjoint at one fixed law. The
angular vectors need no sign assumption. Each width is checked at
the first admissible time using two scalar readings on each leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution)
open Selection.Threshold (Fiber)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber}

structure Data (C : ℝ → Frame P l) (χ ψ : P.Charge) (R : Requirement P l N) where
  x : Resolution P
  y : Resolution P
  D : P.E →L[ℝ] P.E
  E : P.E →L[ℝ] P.E
  direct : P.project χ (x.state 0) = x.state 0
  back : P.project ψ (y.state 0) = y.state 0
  unit : terminal χ D = P.ground χ
  contract : ‖D‖ ≤ 1
  adjoint : ‖E‖ ≤ 1
  step : Doubles N C D
  reverse : Doubles N C E
  tables : ∀ᶠ j in atTop, ∃ t : Disk.Table l N (Axial.width j),
    First C t.board t.board.signed (D (x.state 3)) ∧
    First C t.board (t.board.conjugate t.board.signed) (E (y.state 3)) ∧ R j t.board E

variable {C : ℝ → Frame P l} {χ ψ : P.Charge} {R : Requirement P l N}
  (A : Data C χ ψ R)

def Chosen (j : ℕ) (J : Board.Patch N (Axial.width j)) : Prop :=
  ∃ (b : Board l N (Axial.width j)) (T : ∀ i, Square.Map (size (Axial.width j) (N i))),
    b.Resolves b.signed A.x A.D ∧ b.Resolves (b.conjugate b.signed) A.y A.E ∧
    Disk.Readings C χ A.x A.y A.D A.E R j b A.E ∧ b.Fitted J T b.signed ∧ Strong b T

theorem Data.select (hn : Tendsto N l atTop) :
    ∃ J : Family N Axial.width, ∀ᶠ j in atTop, Chosen A j (J j) := by
  let : ∀ j : ℕ, Nonempty (Board.Patch N (Axial.width j)) :=
    fun _ => ⟨fun _ => ⟨fun _ => 0,continuous_const,fun _ => le_rfl⟩⟩
  refine ⟨fun j => Classical.epsilon (Chosen A j),?_⟩
  filter_upwards [A.tables] with j hj
  obtain ⟨t,hf,hg,hR⟩ := hj
  have ha := Axial.width_pos j
  have hb := signed_bound t.board
  have hc := conjugate_bound t.board
  have hi : ∀ᶠ i in l, Isometry (image (t.board.rep i)) := .of_forall t.isometry
  have hx := hf.measurements hn ha t.bound hb A.contract A.step
  have hy := hg.measurements hn ha t.bound hc A.adjoint A.reverse
  obtain ⟨J,T,hT,hv⟩ := t.board.clamp.realize (size_large ha hn) t.board.cyclic
  have hu : Chosen A j J :=
    ⟨t.board,T,hx.resolves hn ha t.bound hb,hy.resolves hn ha t.bound hc,
      ⟨hx.reads hn t.bound hi A.unit,rfl,hy.planeTest hn ha t.bound hc hi,
        hx.planeTest hn ha t.bound hb hi,t.bound,hx,hy,hR⟩,
      ⟨hT,(hv 0).1,(hv 0).2⟩,hv⟩
  exact Classical.epsilon_spec (show ∃ J, Chosen A j J from ⟨_,hu⟩)

theorem Data.aligned {J : Family N Axial.width} (h : ∀ᶠ j in atTop, Chosen A j (J j)) :
    Aligned C A.x A.D J := by
  filter_upwards [h] with j hj m hm u hu
  obtain ⟨b,T,hx,_,hr,hJ,_⟩ := hj
  exact integer hx hr.forward hJ m hm hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed
end
