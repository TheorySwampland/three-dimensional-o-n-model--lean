module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Assembly.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Trace

/-! Realize sparse thermal traces at the moving spatial origin of a periodic section. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light.Slab
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Planar.Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open Word (Regular Period limits)
open Surface.Plane (Whole unitVector step)
open Surface.Plane.Edge (digit)
open scoped Topology ComplexInnerProductSpace Matrix.Norms.L2Operator

open Matrix
open Surface.Plane.Speed.Mirror.Time (Span)

variable (β : Length.Band) (P : Period)

open Word.Period (evaluate)

theorem mark {s : Finset Bit} {v : ℕ × ℕ} (h : P.Fits v s)
    (M : Matrix (Row s) (Row s) ℂ) {L : ℕ+}
    (u : Cylinder.High.Torus L (P.b v.1) (P.d v.1) → Angular.Bits v.2) (k : ℕ) :
    Strip.Cycle.mark β (P.present v M) u k = translate k (Surface.Plane.Speed.Mirror.Assembly.kernel β M) (P.evaluate v L u) := by
  rw [Strip.Cycle.mark,P.present_eq v h.1]
  simpa only [Int.cast_natCast,evaluate] using
    Strip.Angular.ratio_matrixPeriod_word β (P.a v.1) h.1 h.2 M u (k : ℤ)

theorem average_eq (v : ℕ × ℕ) (L : ℕ+) (F : Config → ℂ) :
    average β (Cylinder.High.box L (P.b v.1) (P.d v.1)) v.2 F =
      Torus.averageWith Angular.canonical (β : ℝ) (Cylinder.High.box L (P.b v.1) (P.d v.1)) v.2
        (fun u => F (P.evaluate v L u)) := by
  exact (Torus.averageWith_reindex (n := v.2) (L := L) (β : ℝ) (P.a v.1)
    (fun u => F (extendPeriod (Cylinder.High.box L (P.b v.1) (P.d v.1))
      (Angular.canonical v.2 ∘ u)))).symm

/-- A trace of a word occupying exactly D steps, with q unmarked steps
for closing the two endpoint tests. -/
def finish (q : ℕ → ℕ+) (D : ℕ) (v : ℕ × ℕ) : P.Op v →ₗ[ℂ] ℂ where
  toFun M := (M * K β P v ^ (q v.1).val).trace /
    (Strip.Flat.Z β v.2 (Equator.Loop.Time.Light.Slab.Flat.extend (q v.1) D) (P.b v.1) (P.d v.1) : ℂ)
  map_add' M N := by rw [add_mul,trace_add,add_div]
  map_smul' z M := by rw [smul_mul_assoc,trace_smul,smul_eq_mul,mul_div_assoc]; rfl

theorem finish_apply (q : ℕ → ℕ+) (D : ℕ) (v : ℕ × ℕ) (M : P.Op v) :
    finish β P q D v M = (M * K β P v ^ (q v.1).val).trace /
      (Strip.Flat.Z β v.2 (Equator.Loop.Time.Light.Slab.Flat.extend (q v.1) D) (P.b v.1) (P.d v.1) : ℂ) := rfl

variable (q : ℕ → ℕ+) (hq : Tendsto (fun i => (q i).val) atTop atTop)

include hq in
theorem span {A : Whole β →L[ℂ] Whole β}
    {n : ℕ} (a : Span β n A) (h : Regular (XY.freeState β) a.value) {D : ℕ} {f : ℕ × ℕ → ℂ}
    (hf : ∀ᶠ v in limits,
      f v = Torus.averageWith Angular.canonical (β : ℝ)
        (Cylinder.High.box (Equator.Loop.Time.Light.Slab.Flat.extend (q v.1) D) (P.b v.1) (P.d v.1)) v.2
        (fun u => a.value (P.evaluate v (Equator.Loop.Time.Light.Slab.Flat.extend (q v.1) D) u))) :
    Tendsto f limits (𝓝 ⟪(unitVector β),A ((unitVector β))⟫) := by
  let l : ℕ → ℕ+ := fun i => Equator.Loop.Time.Light.Slab.Flat.extend (q i) D
  have hl : Tendsto (fun i => (l i).val) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (q i).val D) hq
  refine (average_span β a h (P.box l) (P.box_inj hl)).congr' ?_
  filter_upwards [hf] with v hv
  exact (average_eq β P v (l v.1) a.value).trans hv.symm

variable {s : Finset Bit}

include hq in
theorem close (M : Matrix (Row s) (Row s) ℂ) :
    Tendsto (fun v : ℕ × ℕ => Strip.Flat.close β (q v.1) (P.present v M))
      limits (𝓝 ⟪(unitVector β),digit β s M ((unitVector β))⟫) := by
  refine span β P q hq (D := 0) (Surface.Plane.Speed.Mirror.Assembly.ordinary β M).toSpan (regular_first β M) ?_
  filter_upwards [P.fits s] with v hv
  have he := Strip.Cycle.average_one β v.2 (P.b v.1) (P.d v.1) (q v.1) (P.present v M)
  refine he.trans ?_
  apply congrArg (Torus.averageWith Angular.canonical (β : ℝ) (P.box q v.1) v.2)
  funext u
  rw [mark β P hv M u, Nat.cast_zero,Recovery.Plane.Sheet.Mirror.Time.translate_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial
end
