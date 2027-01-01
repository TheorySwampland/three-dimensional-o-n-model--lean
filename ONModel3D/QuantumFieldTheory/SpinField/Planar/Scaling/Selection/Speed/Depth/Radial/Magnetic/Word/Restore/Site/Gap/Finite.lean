module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Moment

/-! Each finite approximation has a single coefficient for both components
and all annuli, with a uniform cost determined by one fourth moment. -/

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

def Gap (μ : FieldLaw 2) (W : Reader (A × Tag.Bits)) (δ : ℝ)
    (ψ : RealTest) (c p B : ℝ) : Prop :=
  ∀ (x y : Point 2) (r : Spacing) (i : Fin 2) (R : ℝ),
    64*r.val ≤ R → 8*radius (x-y) ≤ R →
    Dual μ y R (Spherical.Cell.error ψ W c i ∘ affine δ x r) ((32*r.val/R)^p * B)

include s hg in
theorem finite_gap (ho : SignedLaw μ) (hC : fourth μ ψ ≤ C)
    (hψ : (Sphere.magnetic ψ).localCell) (hl : 0 < lo)
    (h : Height μ δ ψ W p lo hi) :
    ∃ c ∈ Set.Icc lo hi, Gap μ W δ ψ c p (1 + hi*(1+C)) := by
  obtain ⟨c,hc,h⟩ := h
  have hp := hl.trans_le hc.1
  have hb := hp.trans_le hc.2
  have h₀ : 0 ≤ C := le_trans (integral_nonneg fun _ => by positivity) hC
  refine ⟨c,hc,?_⟩
  intro x y r i R hr hy
  obtain ⟨X,hx,h⟩ := h i
  have he : Spherical.Cell.error ψ W c i = (Sphere.remainder X (spinRow ψ i) c).apply := by
    funext ω
    rw [Sphere.remainder_apply,← hx.2]
    rfl
  have hs := error_second (spin_moment s ho hC i) (by positivity) W
    ((abs_of_pos hp).trans_le hc.2)
  rw [he] at hs ⊢
  exact high_dual s hg (hx.1.join (spin_local hψ i) _ _) hs (by positivity) h hr hy

theorem Gap.test {B : ℝ} (h : Gap μ W δ ψ c p B)
    (hψ : MemLp (spin ψ i) 2 μ.toMeasure) (hc : Stress.ConformalLaw μ δ)
    (hB : 0 ≤ B) (hr : 64*r.val ≤ R) (hy : 8*radius (x-y) ≤ R) :
    Second μ.toMeasure (shadow μ (Spherical.Cell.error ψ W c i ∘ affine δ x r) y R)
      ((32*r.val/R)^p * B) := by
  have hR : 0 < R := lt_of_lt_of_le (mul_pos (by norm_num) r.property) hr
  exact (h x y r i R hr hy).second
    ((error_mem hψ W c).comp_measurePreserving (preserving hc x r))
    (mul_nonneg (Real.rpow_nonneg (div_nonneg (mul_nonneg (by norm_num) r.property.le)
      hR.le) _) hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
