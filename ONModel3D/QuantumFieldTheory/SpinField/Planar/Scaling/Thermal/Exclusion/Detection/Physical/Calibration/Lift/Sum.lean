module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Region

/-! The simultaneous finite-vector lifts are stable under linear
combinations with the corresponding triangle bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift

open Filter
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Recover
open scoped InnerProductSpace Topology
attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index} {P : Patch} {J : H →ₗᵢ[ℂ] Space V Wave.Layer}
    {M : VonNeumannAlgebra H} {A B : H →L[ℂ] H} {s : Finset H} {C D : ℝ}

theorem operator_add (V : Ultrafilter Index) (X Y : operators Wave.Layer) :
    operator V (X+Y) = operator V X + operator V Y := by
  apply operator_ext
  intro v
  rw [_root_.add_apply,operator_vector,operator_vector,operator_vector,← map_add]
  rfl

theorem operator_smul (V : Ultrafilter Index) (z : ℂ) (X : operators Wave.Layer) :
    operator V (z • X) = z • operator V X := by
  apply operator_ext
  intro v
  rw [_root_.smul_apply,operator_vector,operator_vector,← map_smul]
  rfl

theorem on_add {X Y : operators Wave.Layer} (hX : Wave.On V P X) (hY : Wave.On V P Y) :
    Wave.On V P (X+Y) := by
  filter_upwards [hX,hY] with i hx hy
  obtain ⟨hs,A,hA⟩ := hx
  obtain ⟨_,B,hB⟩ := hy
  refine ⟨hs,A+B,?_⟩
  change X.val i + Y.val i = _
  simp only [hA,hB,← Edge.regionHom_apply,map_add]

theorem on_smul {X : operators Wave.Layer} (hX : Wave.On V P X) (z : ℂ) :
    Wave.On V P (z • X) := by
  filter_upwards [hX] with i hx
  obtain ⟨hs,A,hA⟩ := hx
  refine ⟨hs,z • A,?_⟩
  change z • X.val i = _
  simp only [hA,← Edge.regionHom_apply,map_smul]

theorem Fits.add (ha : Fits J P s A C) (hb : Fits J P s B D) :
    Fits J P s (A+B) (C+D) := by
  obtain ⟨X,hX,hc,h₁⟩ := ha
  obtain ⟨Y,hY,hd,h₂⟩ := hb
  refine ⟨X+Y,on_add hX hY,fun i => ?_,fun x hx => ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (hc i) (hd i))
  simp only [operator_add,star_add,_root_.add_apply,map_add,
    (h₁ x hx).1,(h₁ x hx).2,(h₂ x hx).1,(h₂ x hx).2,and_self]

theorem Fits.scale (ha : Fits J P s A C) (z : ℂ) :
    Fits J P s (z • A) (‖z‖*C) := by
  obtain ⟨X,hX,hc,h⟩ := ha
  refine ⟨z • X,on_smul hX z,fun i => ?_,fun x hx => ?_⟩
  · change ‖z • X.val i‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hc i) (norm_nonneg _)
  simp only [operator_smul,star_smul,_root_.smul_apply,map_smul,
    (h x hx).1,(h x hx).2,and_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Lift
end
