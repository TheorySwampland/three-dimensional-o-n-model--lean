module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Radial.Dual
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Conditional expectations are linear modulo null sets. Carry the second
moment bound to the concrete representative used by the packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open Meet.Calibration (square_eq second_of_norm)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {R : ℝ}
    {f g : Field 2 → ℝ}

open Meet.Calibration (add multiply enlarge)
variable {a b : ℝ}

theorem second_ae (h : Second μ.toMeasure f C) (he : f =ᵐ[μ.toMeasure] g) :
    Second μ.toMeasure g C := by
  refine ⟨(memLp_congr_ae he).mp h.1,le_trans (le_of_eq (integral_congr_ae ?_)) h.2⟩
  filter_upwards [he] with ω hω
  rw [hω]

theorem second_diff {k : Field 2 → ℝ} (h : Second μ.toMeasure (f-g) a)
    (h' : Second μ.toMeasure (g-k) b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Second μ.toMeasure (f-k) (a+b) := by
  simpa only [sub_add_sub_cancel] using add h h' ha hb

theorem second_reverse (h : Second μ.toMeasure (f-g) a) (ha : 0 ≤ a) :
    Second μ.toMeasure (g-f) a := by
  simpa only [neg_one_smul,neg_sub,abs_neg,abs_one,one_mul] using multiply (-1) h ha

theorem shadow_smul (a : ℝ) (f : Field 2 → ℝ) :
    shadow μ (a • f) y R =ᵐ[μ.toMeasure] a • shadow μ f y R :=
  condExp_smul a f _

theorem shadow_sub (hf : MemLp f 2 μ.toMeasure) (hg : MemLp g 2 μ.toMeasure) :
    shadow μ (f-g) y R =ᵐ[μ.toMeasure] shadow μ f y R - shadow μ g y R :=
  condExp_sub (hf.integrable (by norm_num)) (hg.integrable (by norm_num)) _

theorem second_scale (h : Second μ.toMeasure f C) (ha : 0 ≤ a) (hc : 0 ≤ C) :
    Second μ.toMeasure (a • f) (a*C) := by
  simpa only [abs_of_nonneg ha] using multiply a h hc

theorem second_scaled_difference (hf : MemLp f 2 μ.toMeasure)
    (hg : MemLp g 2 μ.toMeasure)
    (h : Second μ.toMeasure (shadow μ (a • f - b • g) y R) C) :
    Second μ.toMeasure (a • shadow μ f y R - b • shadow μ g y R) C :=
  second_ae h ((shadow_sub (hf.const_smul a) (hg.const_smul b)).trans
    ((shadow_smul a f).sub (shadow_smul b g)))

theorem second_shadow_scale (h : Second μ.toMeasure (shadow μ f y R) C)
    (ha : 0 ≤ a) (hc : 0 ≤ C) :
    Second μ.toMeasure (shadow μ (a • f) y R) (a*C) :=
  second_ae (second_scale h ha hc) (shadow_smul a f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
