module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe.Translate

/-! A compact exterior observation has both a finite outer radius and a strict inner margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe

open MeasureTheory Filter Finset Critical
open Recovery.Strong.Magnetic (Window info)
open Recovery.Strong.Exterior (Cylinder)
open Stress.Shear.Net.Law (inner_toLp integral_mul_eq_zero memLp_exp memLp_power)
open Thermal.Bond (Magnetic probe)
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Classical
variable {U : Set (Point 2)} {μ : FieldLaw 2} (hm : FirstZero.RegularLaw μ)
open Network Network.Flow
open Letter.Period.Magnetic.Initial (Layout Polynomial channels)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Packet.Sensor (D)
open Stress.Multiple.Expansion.Window (placeTest placeTest_support)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Bump (mesh)
open Visit (radius)
variable {κ : Type} {F : Frame κ} {m M N n : ℕ} (d : ℝ)

variable (f : Window (outside M))

theorem limits :
    ∃ L : ℕ, M ≤ L ∧ ∃ e : ℝ, 0 < e ∧ ∀ x ∈ tsupport ⇑f.val,
      (M:ℝ)+1/2+e ≤ ‖x‖ ∧ ‖x‖ ≤ L := by
  obtain ⟨B,hB⟩ := f.property.1.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨L,hL⟩ := exists_nat_ge B
  refine ⟨max M L,le_max_left ..,?_⟩
  by_cases h : (tsupport ⇑f.val).Nonempty
  · obtain ⟨y,hy,hl⟩ := f.property.1.exists_isMinOn h continuous_norm.continuousOn
    refine ⟨_,sub_pos.mpr (show (M:ℝ)+1/2 < ‖y‖ from f.property.2 hy),fun x hx => ?_⟩
    rw [add_sub_cancel]
    exact ⟨hl hx,(hB x hx).trans (hL.trans (Nat.cast_le.mpr (le_max_right ..)))⟩
  exact ⟨1,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩

theorem small (L : ℕ) (h : 2*L+1 < N) :
    Visit.radius L N < 1/4 := by
  change (width N:ℝ)⁻¹ * ((L:ℝ)+1/2) < 1/4
  rw [inv_mul_lt_iff₀ (Letter.Period.Magnetic.Report.mesh_pos N)]
  unfold width
  push_cast
  have h' : 2*(L:ℝ)+1 < N := by exact_mod_cast h
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Probe
end
