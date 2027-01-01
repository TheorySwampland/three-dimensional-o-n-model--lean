module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the nearby-center estimate to the chosen separation scale. One
power of the common physical width pays for both rounding and smoothing. -/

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
variable {w : ℝ} {r' : Spacing} {x' z : Point 2}

include s hg in
theorem smooth_shift (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (p : Pivot z y w R)
    (hx : radius (x-z) ≤ w) (hr : r.val ≤ w)
    (hx' : radius (x'-z) ≤ w) (hr' : r'.val ≤ w)
    (hD : 0 < D) (hC : 1 ≤ C) (hw : D ≤ C * R) (i : Fin 2) :
    Second μ.toMeasure (shadow μ (smooth ψ δ D x r i) y R -
      shadow μ (smooth ψ δ D x' r' i) y R) ((2560*C)*(w/R)) := by
  have h := smooth_difference s hg p hu hd hd' hψ hx hr hx' hr' i
  have hR := p.large
  have h₀ := p.positive
  have he := second_scale h (Real.rpow_nonneg (div_pos hD hR).le δ) (by positivity)
  rw [smul_sub] at he
  refine second_ae (enlarge he (by positivity) ?_) ?_
  · exact (mul_le_mul_of_nonneg_right (width_bound hd hd' hD hR hC hw)
      (by positivity : 0 ≤ 128*(20*w/R))).trans_eq (by ring)
  exact (shadow_scale hD hR _ _ _ _ _ _ _).symm.sub (shadow_scale hD hR _ _ _ _ _ _ _).symm

include s hg in
theorem point_shift (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (p : Pivot z y w R)
    (hx : radius (x-z) ≤ w) (hr : r.val ≤ w)
    (hx' : radius (x'-z) ≤ w) (hr' : r'.val ≤ w)
    (hy : 8*radius (x-y) ≤ R) (hD : 0 < D) (hC : 1 ≤ C) (hw : D ≤ C * R)
    (i : Fin 2) (h : Close μ W δ ψ ℓ σ L) (hL : 0 ≤ L) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Second μ.toMeasure (point μ W δ ℓ D x r i y R -
      shadow μ (smooth ψ δ D x' r' i) y R) ((C*L + 2560*C)*(w/R)^σ) := by
  have hR := p.large
  have h₀ := p.positive
  have h₁ : 0 < r.val := r.property
  have h₂ := h.scaled hL hd hd' hD hC hw
    ((mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 64)).trans p.small) hy i
  have h₃ := smooth_shift s hg hu hd hd' hψ p hx hr hx' hr' hD hC hw i
  have hn : 0 < C := zero_lt_one.trans_le hC
  have hg₀ := (power_small hσ hσ' p.positive (by linarith only [p.small,p.positive] : w ≤ R)).1
  rw [add_mul]
  exact second_diff
    (enlarge h₂ (by positivity) (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hr hR.le) hσ.le)
      (by positivity)))
    (enlarge h₃ (by positivity) (mul_le_mul_of_nonneg_left hg₀ (by positivity)))
    (by positivity) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
