module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Step
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Expense
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Clip
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Faces
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Overhead

/-! The entropy on a cube is bounded by the six charged squares and the
explicit costs of discarded sites and side walls, os/vector/surface.md, lines 54–64. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

open MeasureTheory LayerChain

variable {N : ℕ+} {β : ℝ} {r : Fin 3 → ℕ} {b L w : ℕ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def Panel.charge (P : Panel) (hβ : 0 ≤ β) (μ ν : ProbabilityMeasure (SpinConfiguration N)) : ℝ :=
  Surface.charge P.k P.base hβ P.r P.t μ ν

theorem six (hβ : 0 ≤ β) (hb : ∀ k, r k + 2 ≤ b) (hl : b ≤ L)
    (hμ : InRegion β (box (L+b)) μ) (hν : InRegion β (box (L+b)) ν) :
    Lateral.entropy β (box L) μ ν ≤
      (2 * (24 * |β| * ((boundary L \ retained L b r).card : ℝ)) +
        ∑ i, 2 * (panel L b r i).expense β) + ∑ i, (panel L b r i).charge hβ μ ν := by
  have hL : 0 < L := by have := hb 0; omega
  obtain ⟨F,hf,hc⟩ := exists_clipped β L hL (retained L b r) μ ν
  have hw := box_mono (Nat.le_add_right L b)
  have hx := exchange_bound (disjoint_slabs hb hl) F.continuous hf hβ
    (update_panel hb hμ) (update_panel hb hν) Finset.univ
  rw [add_assoc]
  exact entropy_le_of_approx (hμ _ hw).window (hν _ hw).window F.continuous hc
    (mean_le (panel L b r) μ ν hβ F.continuous hf hx)

theorem six_le (hβ : 0 ≤ β) (hb : ∀ k, r k + 2 ≤ b) (hl : b ≤ L)
    (hμ : InRegion β (box (L+b+w)) μ) (hν : InRegion β (box (L+b+w)) ν)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i, (panel L b r i).charge hβ μ ν ≤ ε * ((panel L b r i).base.card : ℝ)) :
    Lateral.entropy β (box L) μ ν ≤
      (2 * (24 * |β| * ((boundary L \ retained L b r).card : ℝ)) +
        ∑ i, 2 * (panel L b r i).expense β) + 54 * ε * (L:ℝ)^2 := by
  have hL : 0 < L := by have := hb 0; omega
  have hw := box_mono (Nat.le_add_right (L+b) w)
  exact (six hβ hb hl (hμ.mono hw) (hν.mono hw)).trans
    (add_le_add le_rfl (side_sum_le L b hL r _ he h))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
