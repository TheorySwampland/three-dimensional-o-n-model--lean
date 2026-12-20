module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffer
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered

/-! A single enlarged box supplies the local kernels at the translated
base points and on the panel interiors, os/vector/surface.md, lines 3–10
and 42–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open MeasureTheory
variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem buffered_panel {b L w : ℕ} {r : Fin 3 → ℕ} (hb : ∀ k, r k + 2 ≤ b)
    (i : Side) (h : InRegion β (box (L+b+w)) μ) :
    Buffered i.1 (L-b) w β (translate (Pi.single i.1 (panel L b r i).t) μ) := by
  intro x hx
  rw [translate_add]
  exact h.translate (shift_subset (L := L) hb i hx w)

theorem update_panel {b L : ℕ} {r : Fin 3 → ℕ} (hb : ∀ k, r k + 2 ≤ b)
    (h : InRegion β (box (L+b)) μ) (i : Side) :
    Updates β (panel L b r i).interior μ :=
  h _ ((panel L b r i).interior_subset.trans (slab_subset hb i))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
