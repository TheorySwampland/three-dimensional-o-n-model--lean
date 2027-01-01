module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform one-motif budget at all intermediate radii. This is the
single-site input to the simultaneous stopping estimate. -/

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

theorem Close.origin (h : Close μ W δ ψ ℓ σ L) (hL : 0 ≤ L) (hσ : 0 < σ)
    (hr : 64*r.val ≤ R) (hy : 8*radius (x-y) ≤ R) (i : Fin 2)
    (hp : Second μ.toMeasure (shadow μ (smooth ψ δ R x r i) y R) 52) :
    Second μ.toMeasure (point μ W δ ℓ R x r i y R) (L+52) := by
  have hr' : r.val ≤ R := by linarith only [hr,show 0 < r.val from r.property]
  have ht := div_pos r.property (r.property.trans_le hr')
  have he := Real.rpow_le_one ht.le ((div_le_one (r.property.trans_le hr')).mpr hr') hσ.le
  have hf := enlarge (h x y r i R hr hy) (by positivity) (mul_le_of_le_one_right hL he)
  simpa only [sub_add_cancel] using add hf hp hL (by norm_num)

include s hg in
theorem Close.budget (h : Close μ W δ ψ ℓ σ L)
    (hu : UnitTwoPoint K δ) (hψ : Pack.Probe Q ψ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hL : 0 ≤ L) (hσ : 0 < σ) (hℓ : 0 < ℓ) (hh : ℓ ≤ hi) :
    Budget μ W δ (hi*(L+52)) := by
  intro x y r i R hr hy
  have he := h.origin hL hσ hr hy i (smooth_bound s hg hu hd hd' hψ hy hr i)
  have hb := second_scale he hℓ.le (by positivity)
  rw [point,smul_smul,mul_div_cancel₀ _ hℓ.ne'] at hb
  exact enlarge hb (by positivity) (mul_le_mul_of_nonneg_right hh (by positivity))

include s hg in
theorem calibrated (hu : UnitTwoPoint K δ)
    (hψ : Pack.Probe Q ψ) (hd : 0 ≤ δ) (hσ : 0 < σ) (hp : δ+σ ≤ p) (hp' : p ≤ 1)
    (hL : 0 < L) (hl : 0 < lo) (hc : c ∈ Set.Icc lo hi)
    (h : Gap μ W δ ψ c p L) :
    let l := lo*probeMass ψ
    let u := hi*probeMass ψ
    let F := 32*L/l
    ∃ ℓ ∈ Set.Icc l u, Close μ W δ ψ ℓ σ F ∧ Budget μ W δ (u*(F+52)) := by
  intro l u F
  have hm := probeMass_pos hψ
  have hl' : 0 < l := mul_pos hl hm
  have hf : 0 ≤ F := (div_pos (mul_pos (by norm_num) hL) hl').le
  have h₁ : l ≤ c*probeMass ψ := mul_le_mul_of_nonneg_right hc.1 hm.le
  have h₂ : c*probeMass ψ ≤ u := mul_le_mul_of_nonneg_right hc.2 hm.le
  have hz := Gap.close s h (hl.trans_le hc.1) hp hp' hL.le hl' h₁
  exact ⟨_,⟨h₁,h₂⟩,hz,Close.budget s hg hz hu hψ hd
    (by linarith only [hp,hp',hσ]) hf hσ (hl'.trans_le h₁) h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
