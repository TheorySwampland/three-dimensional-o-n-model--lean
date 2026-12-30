module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Compact

/-! A moving limit survives integration in a compact factor.
This works successively for the lattice cells, the position of the
sensor and the time parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

namespace Varying

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K : Set X} {L : Set Y} {u : Ultrafilter ℕ}
    {f : ℕ → X × Y → ℝ} {g : X × Y → ℝ}

theorem right (h : Varying u (K ×ˢ L) f g) {z : X} {x : ℕ → X}
    (hz : z ∈ K) (hx : Tendsto x u (𝓝[K] z)) :
    Varying u L (fun i y => f i (x i, y)) (fun y => g (z, y)) := by
  intro w hw y hy
  refine h (z, w) ⟨hz, hw⟩ (fun i => (x i, y i)) ?_
  rw [nhdsWithin_prod_eq]
  exact hx.prodMk hy

variable [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure Y}

theorem integrate [BorelSpace Y] [IsLocallyFiniteMeasure μ] (h : Varying u (K ×ˢ L) f g) (hu : (u : Filter ℕ) ≤ atTop)
    (hk : IsCompact L) (hm : ∀ᶠ i in u, Measurable (f i)) :
    Varying u K (fun i x => ∫ y in L, f i (x, y) ∂μ) (fun x => ∫ y in L, g (x, y) ∂μ) := by
  intro z hz x hx
  refine (h.right hz hx).integral hu hk ?_
  exact hm.mono fun i hi =>
    (hi.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

variable [SFinite μ]

omit [MetricSpace X] [MetricSpace Y] in
theorem measured (hm : ∀ᶠ i in u, Measurable (f i)) (L : Set Y) :
    ∀ᶠ i in u, Measurable (fun x => ∫ y in L, f i (x, y) ∂μ) :=
  hm.mono fun _ hi => (hi.stronglyMeasurable.integral_prod_right' (ν := μ.restrict L)).measurable

end Varying


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
