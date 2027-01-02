module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Support

/-! Recover the actual inverted magnetic component on the common sample. The spin amplitude from the decoder cancels exactly with the physical rescaling. -/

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

theorem recover (Δ : ℝ) (f : SpinTest 2) (ω : Field 2) :
    (Inversion.amount Δ N)⁻¹ * ((Inversion.amount Δ m)⁻¹ *
      (Inversion.amount Δ S₀ * Mirror.recenter Δ m R v N ω f)) =
      ω (retreat m R v N f) := by
  have h (d : ℕ) : Inversion.amount Δ d ≠ 0 := by
    have hd : 0 < (width d:ℝ) := Nat.cast_pos.mpr (width_pos d)
    exact div_ne_zero (pow_ne_zero _ hd.ne') (Real.rpow_pos_of_pos hd _).ne'
  change _ * (_ * (Inversion.amount Δ S₀ * ((Inversion.amount Δ S₀)⁻¹ *
    (Inversion.amount Δ m * (Inversion.amount Δ N * ω (retreat m R v N f)))))) = _
  rw [mul_inv_cancel_left₀ (h S₀),inv_mul_cancel_left₀ (h m),inv_mul_cancel_left₀ (h N)]

theorem read_other (Δ : ℝ) (i : Fin 2) (f : RealTest)
    (a : Recovery.Strong.Magnetic.Window (Mirror.exterior m R v N))
    (ha : a.val = componentTest (N := 2) i f) (ω : Field 2) :
    Mirror.value Δ a (Mirror.other Δ m R v N ω) =
      ω (componentTest (N := 2) i (conjugate (anchor v N) (size m R N) Δ f)) := by
  have h (j : Fin 2) :
      direct (Inversion.probe Δ m (Mirror.expand a) j) =
        componentTest (N := 2) j (kelvin Δ (if j = i then inward (anchor v N) (size m R N) f else 0)) := by
    change componentTest (N := 2) j (kelvin Δ (projectTest (N := 2) j
      (Inversion.pull m S₀ v (Dilation.pull (reciprocalWidth N) a.val)))) = _
    rw [ha,launch]
    erw [project_component (N := 2) j i]
    rfl
  have he : (∑ j, direct (Inversion.probe Δ m (Mirror.expand a) j)) =
      componentTest (N := 2) i (kelvin Δ (inward (anchor v N) (size m R N) f)) := by
    rw [sum_eq_single i,h,ite_eq_left rfl]
    · intro j _ hj
      rw [h,ite_eq_right hj,map_zero]
      refine SchwartzMap.ext fun x => ?_
      erw [componentTest_apply (N := 2) j]
      exact zero_smul ℝ _
    exact fun hp => (hp (mem_univ i)).elim
  change (Inversion.amount Δ N)⁻¹ * ((Inversion.amount Δ m)⁻¹ *
    (Inversion.amount Δ S₀ * ∑ j, Mirror.recenter Δ m R v N ω
      (direct (Inversion.probe Δ m (Mirror.expand a) j)))) = _
  rw [← map_sum,he,recover,retreat_component]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Kelvin
end
