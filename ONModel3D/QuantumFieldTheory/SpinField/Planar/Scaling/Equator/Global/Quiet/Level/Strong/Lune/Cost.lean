module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Slit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Frame
import Mathlib.Tactic.Linarith

/-! The conditional information of the two long arcs is
bounded by the slit cost and the displayed endpoint charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune

open Set Real Metric
open Loop (patch)
open Refined.Latitude (belt widths)
open Refined.Table (annulus innerRadius outerRadius)
open Corner.Shape (radius radius_pos radius_strict)
open Physical (thickness)
open scoped Pointwise

variable {θ r s t e b w h l a : ℝ} {z : ℝ × ℝ} {x y : ℂ}

open Strong.Opening (Slit Frames frameCharge exterior)

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {X : H} {T C : ℝ}

local notation "𝓜" => planeNet G.net

theorem placed_info (m : Seamless 𝓜) (hz : z ∈ patch) :
    info X (placed 𝓜 (orbit z)) (Physical.outer (Loop.Ratio.radius z))
      (Physical.inner (Loop.Ratio.radius z)) =
    chargeAt X (𝓜 (overlap z)) (join (𝓜 (overlap z)) (𝓜 (east z \ closure (west z))))
      (𝓜 (west z \ closure (east z))) := by
  rw [Read.placed_info X 𝓜 (orbit_pos hz)]
  have c := crossed hz
  have hh := info_left (ξ := X) m c
  rw [c.glue m] at hh
  exact hh

theorem positive_side (hz : z ∈ patch) (hb : b ∈ smallWidth) (hw : w ∈ Ioo (4*b) (8*b)) :
    east z \ closure (west z) ⊆
      Strong.Opening.east (annulus z \ closure (overlap z)) Complex.re w := by
  rintro x ⟨hx,hy⟩
  have ha := right (x := x) hz ⟨hx,fun h => hy (subset_closure h)⟩
  exact ⟨⟨by rw [← total hz]; exact .inl hx,
    fun h => hy (closure_mono inter_subset_right h)⟩,
    show w < x.re by linarith only [ha,hw.2,hb.2]⟩

theorem negative_side (hz : z ∈ patch) (hb : b ∈ smallWidth) (hw : w ∈ Ioo (4*b) (8*b)) :
    west z \ closure (east z) ⊆
      Strong.Opening.west (annulus z \ closure (overlap z)) Complex.re w := by
  rintro x ⟨hx,hy⟩
  have ha := left (x := x) hz ⟨hx,fun h => hy (subset_closure h)⟩
  exact ⟨⟨by rw [← total hz]; exact .inr hx,
    fun h => hy (closure_mono inter_subset_left h)⟩,
    show x.re < -w by linarith only [ha,hw.2,hb.2]⟩

variable [TopologicalSpace.SeparableSpace H] {ι : Type*} [Fintype ι]
    {F Y : ι → Set ℂ} {ε : ℝ}

theorem pole_cost (m : Seamless 𝓜) (v : Vacuum X) (g : Vacuum G.vacuum)
    (he : Estimates X 𝓜 48 b ε)
    (hc : ∀ U, IsOpen U → Set.Nonempty U → Cyclic (𝓜 U) G.vacuum)
    (hε : 0 ≤ ε) (hz : z ∈ patch) (hb : b ∈ smallWidth)
    (hw : w ∈ Ioo (4*b) (8*b))
    (hs : Strong.Opening.Slit 𝓜 (overlap z) (annulus z) Complex.re (depth z) 48 b w (reach b z.2))
    (p : Frames 𝓜 (annulus z \ closure (overlap z)) (annulus z) F Y)
    (hy : ∀ x ∈ annulus z, |x.re| ≤ reach b z.2 → depth z x ≤ 8*b → ∃ i, x ∈ Y i) :
    info X (placed 𝓜 (orbit z)) (Physical.outer (Loop.Ratio.radius z))
      (Physical.inner (Loop.Ratio.radius z)) ≤ ENNReal.ofReal (3*ε) +
        ∑ i, frameCharge X 𝓜 (exterior (annulus z)) (F i) (Y i) := by
  rw [placed_info m hz]
  exact hs.ends m v g he hc hε (positive_side hz hb hw) (negative_side hz hb hw) p hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
