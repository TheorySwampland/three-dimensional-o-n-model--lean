module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Relative

/-! The relative charge of a restored visit pays the replacement
on the whole grid. For small initial information the comparison uses
privacy of the original trial region directly. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open NonGaussian (betaChi)

variable {ν : State} {R : ℕ} {N X Z U₀ B F κ : ℝ} {c : Site} {S V J P Λ : Finset Site}
    {Y₀ Y : Panel} (t : Grid ν R N) (g : Gap c R S)

theorem replaced_of_withheld (σ : SpinConfiguration 2) (hF : 0 < F)
    (hprice : Bridge.Relative.Bound ν (tolerance t.α/4) 6 F)
    (p : t.Prepared U₀ B) (hs : step t.J ≤ margin t.α / 16384)
    (hc : 500*U₀*F*t.C ≤ B) (hκ : 4*κ ≤ tolerance t.α)
    (hμ : InRegion betaChi V (volumeLaw betaChi Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hw : 1/g.width ≤ N^t.β) (hV : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hy₀ : Y₀.Fits V Z) (hy : Y.Fits (t.W g J) Z) (hy' : Disjoint Y₀.support (t.W g J))
    (hx : 0 < X) (hz : 0 ≤ Z) (hu : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h : 1/N^4 ≤ cmi (Shell.H (volumeLaw betaChi Λ 0 σ) X V)
      (truth P) (truth J ∪ Y₀.read) (truth (t.W g J)) →
        ∀ q : t.Visit (t.U g J), q.Withheld (t.W g J) (volumeLaw betaChi Λ 0 σ)
          X V J P Y₀ Y B) :
    t.Replaced (t.U g J) (volumeLaw betaChi Λ 0 σ) X V P (truth J ∪ Y₀.read) Y (t.W g J) κ := by
  let μ := volumeLaw betaChi Λ 0 σ
  let I := cmi (Shell.H μ X V) (truth P) (truth J ∪ Y₀.read) (truth (t.W g J))
  let e := fun i => B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) *
    (N^(tolerance t.α/4) * I + 1/N^6)
  have hW : ResamplesWindow betaChi V μ := (hμ V (Subset.refl _)).window
  have h₀ : 0 ≤ I := (Shell.submodular hW X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  have hB : 0 ≤ B := by
    have := p.nonneg
    have := t.resolution.growth.constant_pos
    refine le_trans ?_ hc
    positivity
  have hN := t.size.base
  have ht : t.U g J ⊆ move c (box (2*R)) := Geometry.core_cover g J t.w
  apply t.replacement g hW hw hp hy.1
  intro hi
  refine ⟨e,fun i _ => ?_,t.local_of_visit hs p.room (fun q =>
    (h hi q).relative hF hprice p hc hμ hΛ hV hp hy₀ hy hy' hx hz hu),?_⟩
  · have := t.whiteCost_nonneg 1024 i
    unfold e
    positivity
  · exact (t.spend_ratio (e := e) ht p.large hi (by norm_num) p.room hB
      (fun _ _ => le_rfl) (p.failure ht) hκ p.spend).trans
      (half_le_self (mul_nonneg (Real.rpow_nonneg hN.le _) h₀))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
