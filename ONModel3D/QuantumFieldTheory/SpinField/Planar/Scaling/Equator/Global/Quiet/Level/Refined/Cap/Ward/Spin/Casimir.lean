module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Axis
public import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Abel

/-! A cyclic change of coordinate axes preserves the Casimir. Its
real eigenspaces carry each coordinate generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open StressTensor.Unitarity
open Stress.Visible.Spin (Turn)
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Angular E) {β t : ℝ} {x y : E}

def cycle : Angular E where
  X := A.Y
  Y := A.Z
  Z := A.X
  XY := A.YZ
  YZ := A.ZX
  ZX := A.XY
  skewX := A.skewY
  skewY := A.skewZ
  skewZ := A.skewX

theorem cycle_C (v : E) : (cycle A).C v = A.C v := by
  simp only [cycle,Angular.C]
  abel

def casimir : E →ₗ[ℝ] E :=
  -(A.X.comp A.X) - A.Y.comp A.Y - A.Z.comp A.Z

theorem casimir_apply (v : E) : casimir A v = A.C v := rfl

theorem symmetric : (casimir A).IsSymmetric := by
  intro u v
  rw [casimir_apply,casimir_apply,Angular.C,Angular.C,inner_sub_left,inner_sub_left,
    inner_neg_left,inner_sub_right,inner_sub_right,inner_neg_right,A.skewX,
    A.skewX u (A.X v),A.skewY,A.skewY u (A.Y v),A.skewZ,A.skewZ u (A.Z v)]
  simp only [neg_neg]

def sector (β : ℝ) := Module.End.eigenspace (casimir A) β

theorem mem_sector : x ∈ sector A β ↔ A.C x = β • x :=
  Module.End.mem_eigenspace_iff

theorem sector_X (hx : x ∈ sector A β) : A.X x ∈ sector A β := by
  rw [mem_sector,Conserved.casimir_X,(mem_sector A).mp hx,map_smul]

theorem sector_Y (hx : x ∈ sector A β) : A.Y x ∈ sector A β := by
  have h := Conserved.casimir_X (cycle A) x
  rw [cycle_C,cycle_C,(mem_sector A).mp hx,map_smul] at h
  exact (mem_sector A).mpr h

theorem sector_Z (hx : x ∈ sector A β) : A.Z x ∈ sector A β := by
  have h := Conserved.casimir_X (cycle (cycle A)) x
  rw [cycle_C,cycle_C,cycle_C,cycle_C,(mem_sector A).mp hx,map_smul] at h
  exact (mem_sector A).mpr h

def generator (β : ℝ) : Module.End ℝ (sector A β) :=
  A.X.restrict (fun _ h => sector_X A h)

theorem generator_val (u : sector A β) : (generator A β u).val = A.X u.val := rfl

theorem generator_skew (u v : sector A β) :
    ⟪generator A β u,v⟫ = -⟪u,generator A β v⟫ := A.skewX u.val v.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
