module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Word.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Torus.Angular.Reindex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Flat.Trial

/-! # Closing periodic traces at a moving origin -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram CenterPlane
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open NonGaussian (betaChi)
open scoped Topology ComplexInnerProductSpace


namespace Period

open Light.Plane (Whole step)
open Matrix
open Edge (digit)
open Recovery.Plane.Sheet.Mirror.Time (Span)
open scoped Matrix.Norms.L2Operator

local notation "Ω(" v ")" => UniqueCFT.Entropy.Planar.vacuum Recovery.Plane.face
  (ProbabilityMeasure.toMeasure v)

variable (P : Period) {ν : ProbabilityMeasure Config}

def evaluate (v : ℕ × ℕ) (L : ℕ+) (u : Cylinder.High.Torus L (P.b v.1) (P.d v.1) →
    Angular.Bits v.2) : Config :=
  extendPeriod (Cylinder.High.box L (P.b v.1) (P.d v.1))
    (fun p => Angular.canonical v.2 (u (p.1,p.2 + P.a v.1)))

theorem mark {s : Finset Bit} {v : ℕ × ℕ} (h : P.Fits v s)
    (M : Matrix (Row s) (Row s) ℂ) {L : ℕ+}
    (u : Cylinder.High.Torus L (P.b v.1) (P.d v.1) → Angular.Bits v.2) (k : ℕ) :
    Cycle.mark (P.present v M) u k = translate k (Assembly.kernel M) (P.evaluate v L u) := by
  rw [Cycle.mark,P.present_eq v h.1]
  simpa only [Int.cast_natCast,evaluate] using
    Angular.ratio_matrixPeriod_word (P.a v.1) h.1 h.2 M u (k : ℤ)

theorem average_eq (v : ℕ × ℕ) (L : ℕ+) (F : Config → ℂ) :
    average (Cylinder.High.box L (P.b v.1) (P.d v.1)) v.2 F =
      Torus.averageWith Angular.canonical betaChi (Cylinder.High.box L (P.b v.1) (P.d v.1)) v.2
        (fun u => F (P.evaluate v L u)) := by
  exact (Torus.averageWith_reindex (n := v.2) (L := L) betaChi (P.a v.1)
    (fun u => F (extendPeriod (Cylinder.High.box L (P.b v.1) (P.d v.1))
      (Angular.canonical v.2 ∘ u)))).symm

/-- A trace of a word occupying exactly D steps, with q unmarked steps
for closing the two endpoint tests. -/
def finish (q : ℕ → ℕ+) (D : ℕ) (v : ℕ × ℕ) : P.Op v →ₗ[ℂ] ℂ where
  toFun M := (M * P.K v ^ (q v.1).val).trace /
    (Flat.Z v.2 (Flat.extend (q v.1) D) (P.b v.1) (P.d v.1) : ℂ)
  map_add' M N := by rw [add_mul,trace_add,add_div]
  map_smul' z M := by rw [smul_mul_assoc,trace_smul,smul_eq_mul,mul_div_assoc]; rfl

theorem finish_apply (q : ℕ → ℕ+) (D : ℕ) (v : ℕ × ℕ) (M : P.Op v) :
    P.finish q D v M = (M * P.K v ^ (q v.1).val).trace /
      (Flat.Z v.2 (Flat.extend (q v.1) D) (P.b v.1) (P.d v.1) : ℂ) := rfl

variable (q : ℕ → ℕ+) (hq : Tendsto (fun i => (q i).val) atTop atTop)

include hq in
theorem span {hν : IsFreeBoundaryState betaChi ν} {A : Whole ν →L[ℂ] Whole ν}
    {n : ℕ} (a : Span hν n A) (h : Regular ν a.value) {D : ℕ} {f : ℕ × ℕ → ℂ}
    (hf : ∀ᶠ v in limits,
      f v = Torus.averageWith Angular.canonical betaChi
        (Cylinder.High.box (Flat.extend (q v.1) D) (P.b v.1) (P.d v.1)) v.2
        (fun u => a.value (P.evaluate v (Flat.extend (q v.1) D) u))) :
    Tendsto f limits (𝓝 ⟪Ω(ν),A (Ω(ν))⟫) := by
  let l : ℕ → ℕ+ := fun i => Flat.extend (q i) D
  have hl : Tendsto (fun i => (l i).val) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right (q i).val D) hq
  refine (average_span a h (P.box l) (P.box_inj hl)).congr' ?_
  filter_upwards [hf] with v hv
  exact (P.average_eq v (l v.1) a.value).trans hv.symm

variable (hν : IsFreeBoundaryState betaChi ν) {s : Finset Bit}

include hq in
theorem close (M : Matrix (Row s) (Row s) ℂ) :
    Tendsto (fun v : ℕ × ℕ => Flat.close (q v.1) (P.present v M))
      limits (𝓝 ⟪Ω(ν),digit hν s M (Ω(ν))⟫) := by
  rw [MatrixAction.digit_eq_action]
  refine P.span q hq (D := 0) (Assembly.ordinary hν M).toSpan (regular_first hν M) ?_
  filter_upwards [P.fits s] with v hv
  have he := Cycle.average_one v.2 (P.b v.1) (P.d v.1) (q v.1) (P.present v M)
  refine he.trans ?_
  apply congrArg (Torus.averageWith Angular.canonical betaChi (P.box q v.1) v.2)
  funext u
  rw [P.mark hv M u, Nat.cast_zero,Recovery.Plane.Sheet.Mirror.Time.translate_zero]
  rfl

end Period

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Word
end
