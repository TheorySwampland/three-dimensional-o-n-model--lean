module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Withheld
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Restore

/-! Restore only the interrupted part of the new panel, with the
price relative to the original conditional information. The reference
panel is disjoint from the trial region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open NonGaussian (betaChi)

variable {ν : State} {R : ℕ} {N X Z U₀ B F : ℝ} {U V W J P Λ : Finset Site}
    {Y₀ Y : Panel} {σ : SpinConfiguration 2} {t : Grid ν R N} {q : t.Visit U}

theorem Visit.Withheld.relative (h : q.Withheld W (volumeLaw betaChi Λ 0 σ) X V J P Y₀ Y B)
    (hF : 0 < F) (hprice : Bridge.Relative.Bound ν (tolerance t.α/4) 6 F)
    (p : t.Prepared U₀ B) (hc : 500*U₀*F*t.C ≤ B)
    (hμ : InRegion betaChi V (volumeLaw betaChi Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hV : J ∪ W ∪ P ⊆ V) (hp : Disjoint P W)
    (hy₀ : Y₀.Fits V Z) (hy : Y.Fits W Z) (hy' : Disjoint Y₀.support W)
    (hx : 0 < X) (hz : 0 ≤ Z) (hu : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r) :
    let μ := volumeLaw betaChi Λ 0 σ
    let I := cmi (Shell.H μ X V) (truth P) (truth J ∪ Y₀.read) (truth W)
    q.Restored μ X V J P Y₀ Y (B/N^9 +
      B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height q.i) *
        (N^(tolerance t.α/4) * I + 1/N^6)) := by
  intro μ I
  have hi : 0 ≤ I := (Shell.submodular (hμ V (Subset.refl _)).window X).cmi_nonneg_of_disjoint
    (truth_disjoint hp)
  have hj : J ⊆ V := subset_union_left.trans (subset_union_left.trans hV)
  have hw : W ⊆ V := subset_union_right.trans (subset_union_left.trans hV)
  have he := Shell.Restore.relative t.resolution.growth.free hF hprice σ Y₀ Y h.comparison
    hμ hΛ hj hw (subset_union_right.trans hV) subset_union_left h.previous h.current
    h.magnetic hy₀ hy hy' hx hz t.size.one (p.reopen q.active hu) q.positive q.unit hp
    h.removed h.room h.generated h.clear
  have hz' : Z/X ≤ U₀ * whitePrice ν t.α R t.r :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hz one_le_two) hx.le).trans hu
  have hb := p.ratio_price q.active q.selected (T := q.cut) (Subset.refl _)
    (div_nonneg hz hx.le) hz' hF.le hc hi
  exact he.weaken (add_le_add le_rfl hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
