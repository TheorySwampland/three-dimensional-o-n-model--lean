module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Mark

/-! The calibrated child depth matches the ratio between
the private grid and the inner template word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Window (shrink reduced shrink_point shrink_tested)
open Letter.Period.Magnetic.Recovery.Seed (separate_eq product_normal)
open Letter.Period.Magnetic.Placement (place)
open Function (update update_self update_of_ne)
variable {γ : ℝ} {θ : Wide} (h : Slot.Room F u θ γ) (k : ℕ)
    (L T : Layout F u v n)

open Acceleration.Menu (Size Fits inner)
open Acceleration.Support (toSingle)
variable {p : Flow.Pattern} {j i : ℕ} (b : Size F (scale F ℓ).val j i)
    (hf : Fits F u (scale F ℓ).val m j i p) (D : Grading F m)

theorem mesh_scale (hl : 0 < u)
    (he : r / (width m:ℝ) * F.ratio.val^k = (scale F i).val)
    (x : Fin p.size) :
    (layout ℓ D h.upper (chosen ℓ hf hl)).scale x =
      (inner b h hf).scale x * scale F k := by
  apply Subtype.ext
  change r * (Letter.Period.Magnetic.Report.tile F m 0).val =
    (scale F i).val * (scale F k).val
  rw [Letter.Period.Magnetic.Report.tile_zero,Slot.scale_val F k,← he,mul_assoc,
    mul_inv_cancel₀ (pow_pos F.ratio.property _).ne',mul_one,div_eq_mul_inv]

theorem mesh_product (hl : 0 < u)
    (he : r / (width m:ℝ) * F.ratio.val^k = (scale F i).val)
    (Y : Fin p.size → Mass F u) :
    assemble ℓ D h.upper h.fit.one θ (chosen ℓ hf hl) Y =
      toSingle r ((inner b h hf).product θ h.fit.one h.upper (shrink h k ∘ Y)) :=
  congrArg (toSingle r) (reduced_product h k (inner b h hf)
    (layout ℓ D h.upper (chosen ℓ hf hl)) rfl (mesh_scale ℓ h k b hf D hl he) Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
