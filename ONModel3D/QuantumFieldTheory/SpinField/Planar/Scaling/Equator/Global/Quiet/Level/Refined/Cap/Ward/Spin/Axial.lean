module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Covariant

/-! The Casimir preserves the fixed vectors for all transverse
orthogonal motions and the central inversion. Thus one may split
spin while keeping both of the symmetries of a disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open Critical
open Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)
local notation "K" => Stress.magneticExtension (normalizedKernel Q)
local notation "angles₀" => angles s.geometry.conformal s.geometry.bounded
variable {d : ℝ} {W : Submodule ℝ (Space (Stress.magneticExtension (normalizedKernel Q)) Δ)}
local notation "A" => angles₀ d
open QFTInfra.CFT (axis)
variable {v : Primary (Stress.magneticExtension (normalizedKernel Q)) Δ d}

def axial (W : Submodule ℝ (Space K Δ)) (d : ℝ) : Submodule ℝ (Primary K Δ d) where
  carrier := {v | v.val ∈ W ∧
    (∀ B : Stress.Tensor, B.transpose * B = 1 → B.mulVec (axis 0) = axis 0 →
      spatial K Δ B v.val = v.val) ∧ spatial K Δ (-1) v.val = v.val}
  zero_mem' := ⟨W.zero_mem,fun _ _ _ => map_zero _,map_zero _⟩
  add_mem' {x y} hx hy := by
    refine ⟨W.add_mem hx.1 hy.1,fun B hB he => ?_,?_⟩
    · rw [Submodule.coe_add,map_add,hx.2.1 B hB he,hy.2.1 B hB he]
    rw [Submodule.coe_add,map_add,hx.2.2,hy.2.2]
  smul_mem' c x hx := by
    refine ⟨W.smul_mem c hx.1,fun B hB he => ?_,?_⟩
    · rw [Submodule.coe_smul_of_tower,map_smul,hx.2.1 B hB he]
    rw [Submodule.coe_smul_of_tower,map_smul,hx.2.2]

theorem mem_axial : v ∈ axial W d ↔ v.val ∈ W ∧
    (∀ B : Stress.Tensor, B.transpose * B = 1 → B.mulVec (axis 0) = axis 0 →
      spatial K Δ B v.val = v.val) ∧ spatial K Δ (-1) v.val = v.val := Iff.rfl

theorem fixed_C {B : Stress.Tensor} (hB : B.transpose * B = 1)
    (h : spatial K Δ B v.val = v.val) : spatial K Δ B ((A).C v).val = ((A).C v).val := by
  have he : frame s hB v = v := Subtype.ext h
  rw [← frame_val s hB,← covariant,he]

theorem axial_C (h : Rotations W) (hv : v ∈ axial W d) : (A).C v ∈ axial W d := by
  obtain ⟨hw,hf,he⟩ := mem_axial.mp hv
  exact mem_axial.mpr ⟨preserves_C _ _ (stable s h d) v hw,
    fun B hB h₀ => fixed_C s hB (hf B hB h₀),fixed_C s (by simp) he⟩

theorem axial_span (h : Rotations W) (d : ℝ) :
    Submodule.span ℝ {v : Primary K Δ d | v ∈ axial W d ∧ ∃ m : ℕ,
      (angles₀ d).C v = ((m:ℝ)*(m+1)) • v} = axial W d := by
  let := finite s d
  let : CompleteSpace (axial W d) := FiniteDimensional.completeSpace ℝ _
  exact project_span _ _ (fun _ => axial_C s h) (span s d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
