module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Raise.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Quadratic
import Mathlib.Tactic.Linarith

/-! A spatial difference gains one unit in the energy cutoff
for an arbitrary bounded local observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise

open Critical MeasureTheory Stress
open QFTInfra.Foundation (Point)
open Equator.Rigid (normalizedKernel)
open Critical.Interaction (radius)
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local move)
open Letter.Packet.Field.Annulus.Symmetry.Physical.Translation (radius_le)
open Stress.Insertion.Radial (Band UnitRadius flow_symm band_invariant low_primary transverse_bound)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} {r R : Spacing} {u : Point 2}
    (s : Radial.System Q Δ) {H Y Z : Field 2 → ℝ}

theorem read_sub (h : Local R H) (y : Local R Y) (z : Local R Z)
    (he : Z = H - Y) : z.read s = h.read s - y.read s := by
  have hv : z.vector s = h.vector s - y.vector s := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [z.represents s,h.represents s,y.represents s,
      Lp.coeFn_sub (h.vector s).val (y.vector s).val] with ω hz hh hy hs
    change (z.vector s).val ω = ((h.vector s).val - (y.vector s).val) ω
    rw [hz,he,hs,Pi.sub_apply,Pi.sub_apply,hh,hy]
  rw [Annulus.Local.read,hv,map_sub]
  rfl

theorem enlarge (h : Local r H) (hr : r.val ≤ R.val)
    (hh : h.read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ d)ᗮ) :
    (h.enlarge hr).read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ d)ᗮ := by
  let t : Spacing := ⟨r.val / R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have hd : r.val = R.val * t.val := (mul_div_cancel₀ _ R.property.ne').symm
  rw [h.nested s hd ht.2]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro b hb
  rw [← flow_symm s.geometry.conformal s.geometry.bounded ht]
  exact (Submodule.mem_orthogonal _ _).mp hh _ (band_invariant s.geometry.conformal
    s.geometry.bounded ht d b hb)

theorem difference (h : Local r H) (z : Local R Z) (hu : r.val + radius u ≤ R.val)
    (he : Z = H ∘ move u - H)
    (hh : d < 1 ∨ h.read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ (d-1))ᗮ) :
    z.read s ∈ (Band (magneticExtension (normalizedKernel Q)) Δ d)ᗮ := by
  rw [read_sub s (h.translate u hu) (h.enlarge (radius_le hu)) z he]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro b hb
  rw [inner_sub_right]
  rcases hh with h₀|h₁
  · have hl := low_primary s.geometry.conformal s.geometry.bounded
      (transverse_bound s.geometry.conformal s.geometry.bounded) hb h₀
    rw [h.read_translate s u hu hl,sub_self]
  obtain ⟨b',hb',h'⟩ := read_translate s hb hu
  rw [h' h,← inner_sub_left]
  exact (Submodule.mem_orthogonal _ _).mp (enlarge s h (radius_le hu) h₁) _ hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Raise
end
