module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Rim
import Mathlib.Tactic.Linarith

/-! At almost every angular radius the slit is available on
the actual overlap, with the true annulus as its enlarged region. -/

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

open Strong.Opening (Strip Slit sides rest unread rest_open unread_open)
open Loop.Time Filter MeasureTheory

theorem strip (hz : z ∈ patch) (hb : b ∈ smallWidth) (hw : w ∈ Ioo (4*b) (8*b)) :
    Strip (annulus z \ closure (overlap z)) (depth z) (fun x => |x.re|) 48 b w (reach b z.2) where
  depth := depth_lip _
  width := Strong.Opening.lip_abs horizontal
  regular _ := Lune.regular (by linarith only [hw.1,hb.1])
  gap := by linarith only [hw.2,hb.1,(reach_bounds hb hz.2).1]
  pos := hb.1
  inside _ hx := depth_pos.mpr hx.1
  away _ hx :=
    (show reach b z.2 < 1/60 by linarith only [(reach_bounds hb hz.2).2,hb.2]).trans_le
      (far hz ⟨hx.1,fun h => hx.2 (subset_closure h)⟩)
  bound _ hh _ := depth_bound hz hh

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum Cyclic chargeAt join)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {X : H} {T C : ℝ}

local notation "𝓜" => planeNet G.net

theorem slit (m : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hz : z ∈ patch) (hb : b ∈ smallWidth) (hw : w ∈ Ioo (4*b) (8*b))
    (hs : DualAt 𝓜 (sides (overlap z) Complex.re w))
    (hu : DualAt 𝓜 (rest (depth z) (fun x => |x.re|) w))
    (hv : DualAt 𝓜 (unread (depth z) (fun x => |x.re|) b w (reach b z.2))) :
    Strong.Opening.Slit 𝓜 (overlap z) (annulus z) Complex.re (depth z) 48 b w (reach b z.2) := by
  have c := crossed hz
  have h := (depth_lip z).continuous
  have hf := Complex.continuous_re.abs
  exact ⟨c.first.inter c.last,c.first_bounded.subset inter_subset_left,inside hz,depth_eq _,
    overlap_rim m hz,annulus_rim m hz,line_rim m hr _,horizontal,
    by linarith only [hw.1,hb.1],fun _ hx _ => cover hz hx,strip hz hb hw,hs,
    hu.exterior m.planar (rest_open h hf _),hv.exterior m.planar (unread_open h hf _ _ _)⟩

variable [TopologicalSpace.SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem cuts (q : Lower.Source G τ V) (hr : Corner.Rotations G ξ)
    (ht : θ ∈ belt) (hb : b ∈ smallWidth) :
    ∀ᵐ r : ℝ, r ∈ widths → ∃ w ∈ Ioo (4*b) (8*b),
      Strong.Opening.Slit 𝓜 (overlap (θ,r)) (annulus (θ,r)) Complex.re (depth (θ,r)) 48 b w (reach b r) := by
  filter_upwards [width q ht hb] with r h hu
  obtain ⟨w,hw,hd,he,hf⟩ := h hu
  exact ⟨w,hw,slit (z := (θ,r)) ⟨q.planar,q.circles⟩ hr ⟨ht,hu⟩ hb hw hd he hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Lune
end
