module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Direction

/-! A component reaches only supports close to each of its parent
roots. These restrictions pass unchanged to its differential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Projection Finset Real
open scoped Classical

variable {X Y : Type} [Fintype X] [Fintype Y]
    {c : Canvas X} {d : Canvas Y}
    {G : Finset X → Type} [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℂ (G i)]
    {H : Finset Y → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    {v : ↥(c.space ℂ G)} {z : ↥(d.space ℂ H)}
    {r : X → ℝ} {s : Y → ℝ} {A B : ℝ}

variable {f : ↥(c.space ℂ G) → ↥(d.space ℂ H)} {k : ℕ}

structure Cone (r : X → ℝ) (s : Y → ℝ) (k : ℕ)
    (f : ↥(c.space ℂ G) → ↥(d.space ℂ H)) : Prop where
  localize : ∀ y, ∀ t ∈ d.live, y ∈ t → ∀ v w,
    (∀ i ∈ c.live, s y - (k:ℝ)/4 ≤ height r i → c.atSet ℂ G i v = c.atSet ℂ G i w) →
    d.atSet ℂ H t (f v) = d.atSet ℂ H t (f w)
  extent : ∀ y, ∀ t ∈ d.live, y ∈ t → s y + (k:ℝ)/4 < height s t →
    ∀ v, d.atSet ℂ H t (f v) = 0

namespace Cone

variable (h : Cone r s k f)
include h

theorem truncate {a : ↥(c.space ℂ G)} (ha : AnalyticAt ℂ f a)
    (y : Y) {t : Finset Y} (ht : t ∈ d.live) (hy : y ∈ t) :
    d.atSet ℂ H t (fderiv ℂ f a v) =
      d.atSet ℂ H t (fderiv ℂ f a (cut r (s y-(k:ℝ)/4) v)) := by
  refine directional ha _ fun u => h.localize y t ht hy _ _ ?_
  intro i hi hr
  rw [map_add,map_add,map_smul,map_smul,cut_apply _ _ _ hi,ite_eq_left hr]

theorem zero {a : ↥(c.space ℂ G)} (ha : AnalyticAt ℂ f a)
    (y : Y) {t : Finset Y} (ht : t ∈ d.live) (hy : y ∈ t)
    (hh : s y + (k:ℝ)/4 < height s t) : d.atSet ℂ H t (fderiv ℂ f a v) = 0 := by
  have he := directional ha (d.atSet ℂ H t) (x := v) (y := 0)
    fun _ => (h.extent y t ht hy hh _).trans (h.extent y t ht hy hh _).symm
  simpa only [map_zero] using he

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
