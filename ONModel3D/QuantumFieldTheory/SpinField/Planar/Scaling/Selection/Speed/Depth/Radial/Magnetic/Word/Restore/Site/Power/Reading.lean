module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Smooth.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Normalize the bounded reader and the smooth field using one and the
same amplitude. Their conditional readings differ by the spectral gain. -/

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

def Close (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ : ℝ) (ψ : RealTest)
    (ℓ σ L : ℝ) : Prop :=
  ∀ (x y : Point 2) (r : Spacing) (i : Fin 2) (R : ℝ),
    64*r.val ≤ R → 8*radius (x-y) ≤ R →
    Second μ.toMeasure (point μ W δ ℓ R x r i y R -
      shadow μ (smooth ψ δ R x r i) y R) (L*(r.val/R)^σ)

theorem spin_placed (ψ : RealTest) (δ : ℝ) (x : Point 2) (r : Spacing) (i : Fin 2) :
    spin (placeTest δ r x ψ) i = spin ψ i ∘ affine δ x r :=
  move_apply (spinRow ψ i) δ x r

theorem motif_mem (W : Reader (A × Tag.Bits)) (δ : ℝ) (x : Point 2) (r : Spacing)
    (i : Fin 2) : MemLp (motif W δ x r i) 2 μ.toMeasure :=
  MemLp.of_bound motif_measurable.aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (motif_le ω))

include s in
theorem smooth_mem (ψ : RealTest) (D : ℝ) (x : Point 2) (r : Spacing) (i : Fin 2) :
    MemLp (smooth ψ δ D x r i) 2 μ.toMeasure :=
  (Spherical.Cell.mem (spin_square s (placeTest δ r x ψ) i)).const_smul _

theorem error_placed (hc : 0 < c) (D : ℝ) (W : Reader (A × Tag.Bits))
    (ψ : RealTest) (δ : ℝ) (x : Point 2) (r : Spacing) (i : Fin 2) :
    ((D/r.val)^δ / (c*probeMass ψ)) • (Spherical.Cell.error ψ W c i ∘ affine δ x r) =
      ((D/r.val)^δ / (c*probeMass ψ)) • motif W δ x r i - smooth ψ δ D x r i := by
  rw [smooth,spin_placed]
  have he : ((D/r.val)^δ / (c*probeMass ψ))*c = (D/r.val)^δ / probeMass ψ := by
    rw [mul_comm c,← div_div,div_mul_cancel₀ _ hc.ne']
  funext ω
  change ((D/r.val)^δ / (c*probeMass ψ)) * (motif W δ x r i ω -
    c * spin ψ i (affine δ x r ω)) = _ - (D/r.val)^δ / probeMass ψ * spin ψ i (affine δ x r ω)
  rw [mul_sub,← mul_assoc,he]
  rfl

include s in
theorem Gap.close (h : Gap μ W δ ψ c p B) (hc : 0 < c) (hp : δ+σ ≤ p) (hp' : p ≤ 1)
    (hB : 0 ≤ B) (hl : 0 < lo) (hℓ : lo ≤ c*probeMass ψ) :
    Close μ W δ ψ (c*probeMass ψ) σ (32*B/lo) := by
  intro x y r i R hr hy
  have hR := (mul_pos (by norm_num : (0:ℝ) < 64) r.property).trans_le hr
  have h₀ := hl.trans_le hℓ
  have hb := h.test (Spherical.Cell.mem (spin_square s ψ i)) s.covariance hB hr hy
  have hn : 0 ≤ (R/r.val)^δ / (c*probeMass ψ) :=
    div_nonneg (Real.rpow_nonneg (div_nonneg hR.le r.property.le) _) h₀.le
  have h' := second_shadow_scale hb hn (mul_nonneg
    (Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) r.property.le) hR.le) _) hB)
  rw [error_placed hc] at h'
  have hm := (motif_mem (μ := μ) W δ x r i).const_smul ((R/r.val)^δ / (c*probeMass ψ))
  have hv := (shadow_sub (y := y) (R := R) hm (smooth_mem s ψ R x r i)).trans
    ((shadow_smul _ _).sub (Filter.EventuallyEq.rfl))
  refine second_ae (enlarge h' ?_ (ratio_price hR r.property
    (by linarith only [hr,show 0 < r.val from r.property]) hp hp' hB hl hℓ)) hv
  exact mul_nonneg hn (mul_nonneg (Real.rpow_nonneg
    (div_nonneg (mul_nonneg (by norm_num) r.property.le) hR.le) _) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
