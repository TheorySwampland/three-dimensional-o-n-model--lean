module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Child
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor
import Mathlib.Tactic.NormNum

/-! Undo the central spatial compression on the very same ambient field. The locations and widths are changed together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin

open MeasureTheory Network Network.Flow Critical Finset
open QFTInfra.Foundation (Point Config)
open Reference (Reader)
open Slot (Mass)
open Scaling.Selection.Letter.Period.Magnetic.Initial
open Scaling.Selection.Letter.Period.Magnetic.Initial.Window
open Stress.Multiple.Expansion.Window (Block placeTest_support)
open Precision.Visit (vacant vacant_value vacant_compact vacant_integral)
open scoped Classical
variable {κ A : Type} [Fintype A] {F : Frame κ} {u q d : ℝ} {g : Layout F u q}
    {θ : Wide} {n : ℕ} {μ : FieldLaw 2} {O : Set (Point 2)} {Z : Field 2 → ℝ}
    {r : Fin n → Spacing} {z : Fin n → Point 2}
    {H : Mobius.Table → ℝ} {f : (Fin n → Mass F u) → ℝ}
    {Y : A → Mass F u} {T : Reader A}
open Precision.Visit (magnify inverse magnify_preserving)
open Stress
open Stress.Multiple.Expansion.Window (placeTest placeTest_comp placeTest_apply)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart (wide)
open Letter.Packet.Sensor (D preserving)
variable {N : ℕ} (hμ : Stress.ConformalLaw μ d)

theorem restore (d : ℝ) (N : ℕ) (ω : Field 2) :
    magnify d (wide N) (D d N ω) = ω := by
  have hw : 0 < (width N:ℝ) := Nat.cast_pos.mpr (width_pos N)
  apply ContinuousLinearMap.ext
  intro f
  change ((width N:ℝ)^(d-3)) • (((width N:ℝ)^3 / (width N:ℝ)^d) •
    ω (Dilation.pull (wide N) (Dilation.pull (inverse (wide N)) f))) = ω f
  rw [smul_smul,Real.rpow_sub hw,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast,
    div_mul_div_cancel₀ (pow_ne_zero _ hw.ne'),div_self (Real.rpow_pos_of_pos hw d).ne',
    one_smul]
  refine congrArg ω (SchwartzMap.ext fun x => ?_)
  change f ((width N:ℝ)⁻¹ • ((width N:ℝ) • x)) = _
  rw [inv_smul_smul₀ hw.ne']

include hμ in
theorem view {v : Field 2 → Field 2} {a : Spacing} {x : Point 2}
    (hv : View μ d a x v) (s : Spacing) :
    View μ d (s * a) (s.val • x) (v ∘ magnify d s) := by
  refine ⟨hv.preserves.comp (magnify_preserving hμ s),fun i f ω => ?_⟩
  rw [Function.comp_apply,hv.places]
  have hm (t : RealTest) :
      magnify d s ω (componentTest i t) = ω (componentTest i (placeTest d s 0 t)) := by
    change (s.val^(d-3)) • ω (Dilation.pull (inverse s) (componentTest i t)) = _
    rw [← map_smul]
    refine congrArg ω (SchwartzMap.ext fun y => ?_)
    change (s.val^(d-3)) • componentTest (N := 2) i t (s.val⁻¹ • y) = _
    rw [componentTest_apply (N := 2) i,componentTest_apply (N := 2) i,placeTest_apply,sub_zero,mul_smul]
    rfl
  rw [hm,placeTest_comp,add_zero]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin
end
