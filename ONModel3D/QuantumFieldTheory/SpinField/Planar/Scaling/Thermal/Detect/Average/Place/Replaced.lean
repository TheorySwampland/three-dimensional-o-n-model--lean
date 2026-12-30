module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Replaced
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relative.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Replace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.White
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Place.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Spend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local

/-! The relative charge of a restored visit pays the replacement on the
whole grid, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale

variable {ν μ : State} {R : ℕ} {N X Z U₀ B E C γ : ℝ} {U V W J P Λ : Finset Site}
    {Y₀ : Panel} (t : Grid β ν R N)

private theorem inductive_of_restored (a : Bridge.Calibration β ν E C γ) (p : t.Prepared U₀ B)
    (hs : step t.J ≤ margin t.α / 16384) (hc : 500 * U₀ * Shell.Fisher.factor E C γ * t.C ≤ B)
    (hμ : ResamplesWindow β V μ) (hp : Disjoint P W)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ q : t.Visit U, q.Restored μ X V J P Y₀ (t.panel W s)
      (B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height q.i))) :
    t.Inductive U W μ X V P (truth J ∪ Y₀.read) B := by
  have hB : 0 ≤ B := by
    have := p.nonneg
    have := t.resolution.growth.constant_pos
    have := Shell.Fisher.factor_pos a
    refine le_trans ?_ hc
    positivity
  let e := fun i => B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i)
  refine t.inductive_of_local hμ hp hB (fun s hu =>
    ⟨e,fun i _ => ?_,t.local_of_visit hs p.room (h s hu),fun _ _ => le_rfl⟩)
  have := t.size.base
  have := t.whiteCost_nonneg 1024 i
  unfold e
  positivity

theorem inductive_finite (a : Bridge.Calibration β ν E C γ) (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (σ : SpinConfiguration 2)
    (p : t.Prepared U₀ B) (hs : step t.J ≤ margin t.α / 16384)
    (hc : 500 * U₀ * Shell.Fisher.factor E C γ * t.C ≤ B)
    (hμ : ResamplesWindow β V (volumeLaw β Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hp : Disjoint P W) (hw : W ⊆ V) (hx : 0 < X) (hz : 0 ≤ Z)
    (hprice : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h₀ : Y₀.Fits V Z) (hy : ∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel W s).Fits W Z)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ q : t.Visit U,
      q.Withheld W (volumeLaw β Λ 0 σ) X V J P Y₀ (t.panel W s) B) :
    t.Inductive U W (volumeLaw β Λ 0 σ) X V P (truth J ∪ Y₀.read) B :=
  t.inductive_of_restored a p hs hc hμ hp fun s hu q =>
    (h s hu q).finite a hmass p hc hμ hΛ hw hx hz hprice h₀ (hy s hu)

end

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)


variable {ν : State} {R : ℕ} {N X Z U₀ B F : ℝ} {U V W J P Λ : Finset Site}
    {Y₀ Y : Panel} {σ : SpinConfiguration 2} {t : Grid β ν R N} {q : t.Visit U}

theorem Visit.Withheld.relative (h : q.Withheld W (volumeLaw β Λ 0 σ) X V J P Y₀ Y B)
    (hF : 0 < F) (hprice : Bridge.Relative.Bound β ν (tolerance t.α/4) 6 F)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (p : t.Prepared U₀ B) (hc : 500*U₀*F*t.C ≤ B)
    (hμ : LayerBridge.Surface.InRegion β V (volumeLaw β Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hV : J ∪ W ∪ P ⊆ V) (hp : Disjoint P W)
    (hy₀ : Y₀.Fits V Z) (hy : Y.Fits W Z) (hy' : Disjoint Y₀.support W)
    (hx : 0 < X) (hz : 0 ≤ Z) (hu : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r) :
    let μ := volumeLaw β Λ 0 σ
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
    h.magnetic hy₀ hy hy' hx hz t.size.one (p.reopen q.active hu)
    (t.reopen_mass q.active hmass) q.positive q.unit hp
    h.removed h.room h.generated h.clear
  have hz' : Z/X ≤ U₀ * whitePrice ν t.α R t.r :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hz one_le_two) hx.le).trans hu
  have hb := p.ratio_price q.active q.selected (T := q.cut) (Subset.refl _)
    (div_nonneg hz hx.le) hz' hF.le hc hi
  exact he.weaken (add_le_add le_rfl hb)

end

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)


variable {ν : State} {R : ℕ} {N X Z U₀ B F κ : ℝ} {c : Site} {S V J P Λ : Finset Site}
    {Y₀ Y : Panel} (t : Grid β ν R N) (g : Gap c R S)

theorem replaced_of_withheld (σ : SpinConfiguration 2) (hF : 0 < F)
    (hprice : Bridge.Relative.Bound β ν (tolerance t.α/4) 6 F)
    (hmass : (R:ℝ) * Thermal.m β ≤ 1)
    (p : t.Prepared U₀ B) (hs : step t.J ≤ margin t.α / 16384)
    (hc : 500*U₀*F*t.C ≤ B) (hκ : 4*κ ≤ tolerance t.α)
    (hμ : LayerBridge.Surface.InRegion β V (volumeLaw β Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hw : 1/g.width ≤ N^t.β) (hV : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hy₀ : Y₀.Fits V Z) (hy : Y.Fits (t.W g J) Z) (hy' : Disjoint Y₀.support (t.W g J))
    (hx : 0 < X) (hz : 0 ≤ Z) (hu : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h : 1/N^4 ≤ cmi (Shell.H (volumeLaw β Λ 0 σ) X V)
      (truth P) (truth J ∪ Y₀.read) (truth (t.W g J)) →
        ∀ q : t.Visit (t.U g J), q.Withheld (t.W g J) (volumeLaw β Λ 0 σ)
          X V J P Y₀ Y B) :
    t.Replaced (t.U g J) (volumeLaw β Λ 0 σ) X V P (truth J ∪ Y₀.read) Y (t.W g J) κ := by
  let μ := volumeLaw β Λ 0 σ
  let I := cmi (Shell.H μ X V) (truth P) (truth J ∪ Y₀.read) (truth (t.W g J))
  let e := fun i => B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) *
    (N^(tolerance t.α/4) * I + 1/N^6)
  have hW : ResamplesWindow β V μ := (hμ V (Subset.refl _)).window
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
    (h hi q).relative hF hprice hmass p hc hμ hΛ hV hp hy₀ hy hy' hx hz hu),?_⟩
  · have := t.whiteCost_nonneg 1024 i
    unfold e
    positivity
  · exact (t.spend_ratio (e := e) ht p.large hi (by norm_num) p.room hB
      (fun _ _ => le_rfl) (p.failure ht) hκ p.spend).trans
      (half_le_self (mul_nonneg (Real.rpow_nonneg hN.le _) h₀))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
