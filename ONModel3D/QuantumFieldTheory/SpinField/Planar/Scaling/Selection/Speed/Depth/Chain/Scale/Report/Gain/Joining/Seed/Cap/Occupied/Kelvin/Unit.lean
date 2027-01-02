module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Scale

/-! Compute the center and radius in the original chart and undo all three changes of physical unit on a single magnetic component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin

open MeasureTheory Finset Critical Reference
open QFTInfra.Foundation (Point Config)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Recovery.Letter.Restart (wide)
open Selection.Letter.Packet.Sensor (D)
open scoped Classical

variable (m R : ℕ) (v : Site) (N : ℕ)
local notation "S₀" => Square.size (m+R+1)

def anchor (v : Site) (N : ℕ) := (width N:ℝ)⁻¹ • embed v

def size (m R N : ℕ) : Spacing :=
  ⟨(width N:ℝ)⁻¹ * Inversion.ratio m (Square.size (m+R+1)),
    mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (width_pos _)))
      (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (width_pos _))) (Nat.cast_pos.mpr (width_pos _)))⟩

theorem launch (i : Fin 2) (f : RealTest) :
    Inversion.pull m S₀ v (Dilation.pull (reciprocalWidth N) (componentTest (N := 2) i f)) =
      componentTest (N := 2) i (inward (anchor v N) (size m R N) f) := by
  refine SchwartzMap.ext fun y => ?_
  rw [Inversion.pull_apply]
  change componentTest (N := 2) i f
    ((width N:ℝ)⁻¹ • (Inversion.ratio m S₀ • y + embed v)) = _
  rw [smul_add,smul_smul]
  erw [componentTest_apply (N := 2) i,componentTest_apply (N := 2) i,inward_apply]
  rfl

def retreat (f : SpinTest 2) :=
  Dilation.pull (wide N) (Dilation.pull (wide m)
    ((Dilation.pull (reciprocalWidth S₀) f).compSubConstCLM ℝ (embed (width m • v))))

theorem retreat_component (i : Fin 2) (f : RealTest) :
    retreat m R v N (componentTest (N := 2) i f) =
      componentTest (N := 2) i (outward (anchor v N) (size m R N) f) := by
  refine SchwartzMap.ext fun x => ?_
  have hw : (width N:ℝ) • (x-anchor v N) = (width N:ℝ) • x - embed v := by
    rw [anchor,smul_sub,smul_inv_smul₀ (Nat.cast_pos.mpr (width_pos _) : (0:ℝ) < width N).ne']
  change componentTest (N := 2) i f ((width S₀:ℝ)⁻¹ •
    ((width m:ℝ) • (width N:ℝ) • x - embed (width m • v))) = _
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,← smul_sub,← hw,
    smul_smul,smul_smul]
  erw [componentTest_apply (N := 2) i,componentTest_apply (N := 2) i,outward_apply]
  have he : (width S₀:ℝ)⁻¹ * (width m:ℝ) * (width N:ℝ) = (size m R N).val⁻¹ := by
    simp only [size,Inversion.ratio,mul_inv_rev,inv_inv]
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
