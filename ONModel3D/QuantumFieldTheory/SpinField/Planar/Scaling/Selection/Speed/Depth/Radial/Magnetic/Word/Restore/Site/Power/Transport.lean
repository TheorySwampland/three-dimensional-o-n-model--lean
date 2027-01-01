module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Measurements normalized at a separation scale inherit the annular
bounds with only the fixed ratio between separation and radius. -/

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

open Critical.Interaction (Kernel radius)
open Spherical Spherical.Cell
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)

variable {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {U W : Reader (A × Tag.Bits)} {ψ : RealTest} {i : Fin 2}
    {p c a b lo hi : ℝ} {ρ : Group3 →* Equiv.Perm A}
    (s : Data μ K δ) (hg : Reference.Generates G μ)

open Stress.Multiple.Expansion.Window (placeTest)
open Meet.Calibration (add multiply enlarge)

variable {Q : FieldLaw 2} {D σ ℓ L B : ℝ}

open Critical.Interaction (UnitTwoPoint)

theorem point_scale (hD : 0 < D) (hR : 0 < R) (r : Spacing)
    (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ ℓ : ℝ) (x y : Point 2) (i : Fin 2) :
    point μ W δ ℓ D x r i y R = (D/R)^δ • point μ W δ ℓ R x r i y R := by
  rw [point,point,smul_smul,← mul_div_assoc,ratio_pow hD hR r.property]

theorem smooth_scale (hD : 0 < D) (hR : 0 < R) (r : Spacing)
    (ψ : RealTest) (δ : ℝ) (x : Point 2) (i : Fin 2) :
    smooth ψ δ D x r i = (D/R)^δ • smooth ψ δ R x r i := by
  rw [smooth,smooth,smul_smul,← mul_div_assoc,ratio_pow hD hR r.property]

theorem shadow_scale (hD : 0 < D) (hR : 0 < R) (r : Spacing)
    (μ : FieldLaw 2) (ψ : RealTest) (δ : ℝ) (x y : Point 2) (i : Fin 2) :
    shadow μ (smooth ψ δ D x r i) y R =ᵐ[μ.toMeasure]
      (D/R)^δ • shadow μ (smooth ψ δ R x r i) y R := by
  rw [smooth_scale hD hR]
  exact shadow_smul _ _

theorem width_bound (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hD : 0 < D) (hR : 0 < R) (hC : 1 ≤ C) (hw : D ≤ C * R) :
    (D/R)^δ ≤ C := by
  refine (Real.rpow_le_rpow (div_nonneg hD.le hR.le) ((div_le_iff₀ hR).mpr hw) hd).trans ?_
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hC hd'

theorem Close.scaled (h : Close μ W δ ψ ℓ σ L) (hL : 0 ≤ L)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hD : 0 < D) (hC : 1 ≤ C) (hw : D ≤ C * R)
    (hr : 64*r.val ≤ R) (hy : 8*radius (x-y) ≤ R) (i : Fin 2) :
    Second μ.toMeasure (point μ W δ ℓ D x r i y R -
      shadow μ (smooth ψ δ D x r i) y R) (C*L*(r.val/R)^σ) := by
  have hR := (mul_pos (by norm_num : (0:ℝ) < 64) r.property).trans_le hr
  have hu : 0 < r.val := r.property
  have he := second_scale (h x y r i R hr hy) (Real.rpow_nonneg (div_pos hD hR).le δ)
    (by positivity)
  rw [smul_sub,← point_scale hD hR] at he
  rw [mul_assoc]
  refine second_ae (enlarge he (by positivity) (mul_le_mul_of_nonneg_right
    (width_bound hd hd' hD hR hC hw) (by positivity))) ?_
  exact EventuallyEq.rfl.sub (shadow_scale hD hR _ _ _ _ _ _ _).symm

include s hg in
theorem smooth_scaled (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hx : 8*radius (x-y) ≤ R) (hr : 64*r.val ≤ R)
    (hD : 0 < D) (hC : 1 ≤ C) (hw : D ≤ C * R) (i : Fin 2) :
    Second μ.toMeasure (shadow μ (smooth ψ δ D x r i) y R) (C*52) := by
  have hR := (mul_pos (by norm_num : (0:ℝ) < 64) r.property).trans_le hr
  have he := second_scale (smooth_bound s hg hu hd hd' hψ hx hr i)
    (Real.rpow_nonneg (div_pos hD hR).le δ) (by norm_num)
  exact second_ae (enlarge he (by positivity) (mul_le_mul_of_nonneg_right
    (width_bound hd hd' hD hR hC hw) (by norm_num))) (shadow_scale hD hR _ _ _ _ _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
