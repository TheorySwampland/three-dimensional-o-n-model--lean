module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Erase.Basic
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! The pinned interior ring separates the two end walls.
Its free-volume density exactly factors over the two walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory Finset
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open StatisticalMechanics.LayerBridge.Exterior (read)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
local notation "collarLaw" => Recovery.Block.Compact.Cut.law

theorem corner_read (ν : ProbabilityMeasure (SpinConfiguration 2)) {Z U V : Finset Site}
    (hZU : Disjoint Z U) (hZV : Disjoint Z V) (hVU : Disjoint (Z ∪ V) U)
    (σ : SpinConfiguration 2) :
    cornerRatio ν betaChi hZU hZV hVU (read Z σ,read U σ,read V σ) =
      Rank.density ν (Z ∪ V ∪ U) σ * Rank.density ν Z σ /
        (Rank.density ν (Z ∪ U) σ * Rank.density ν (Z ∪ V) σ) := by
  change windowDensity 2 (Z ∪ V ∪ U) (betaChi,ν)
      (join hVU (join hZV (read Z σ,read V σ),read U σ)) *
      Rank.density ν Z σ /
        (windowDensity 2 (Z ∪ U) (betaChi,ν) (join hZU (read Z σ,read U σ)) *
          windowDensity 2 (Z ∪ V) (betaChi,ν) (join hZV (read Z σ,read V σ))) = _
  rw [join_read,join_read,join_read]
  rfl

private theorem corner_empty (ν : ProbabilityMeasure (SpinConfiguration 2)) {Z U : Finset Site}
    (hZU : Disjoint Z U) (hZV : Disjoint Z ∅) (hVU : Disjoint (Z ∪ ∅) U)
    (σ : SpinConfiguration 2) (v : Pattern 2 ∅) :
    cornerRatio ν betaChi hZU hZV hVU (read Z σ,read U σ,v) = 1 := by
  have hv : v = read ∅ σ := funext fun i => (Finset.notMem_empty i.val i.property).elim
  rw [hv,corner_read,union_empty,div_self]
  exact (mul_pos (Rank.density_pos ν _ _) (Rank.density_pos ν _ _)).ne'

theorem collar_divide (o : Site) {t : ℕ} (ht : 1 ≤ t) (σ : SpinConfiguration 2) :
    let π := collarLaw (collar o t)
    Rank.density π (zone o t) σ * Rank.density π (ring o t) σ =
      Rank.density π (ring o t ∪ wall o (8*t)) σ * Rank.density π (ring o t ∪ wall o (24*t)) σ := by
  let Ω := collar o t
  let S := zone o t
  let Z := ring o t
  let U := wall o (8*t)
  let W := wall o (24*t)
  let ν := XY.freeLaw betaChi Ω
  have hS : S ⊆ Ω := zone_subset_collar o t
  have hZ : Z ⊆ S := ring_subset_zone
  have hU : U ⊆ S := wall_subset_zone (by omega) (by omega)
  have hW : W ⊆ S := wall_subset_zone (by omega) (by omega)
  have hReg : InRegion betaChi S ν := by
    dsimp only [ν]
    rw [← law_eq_free]
    exact collar_region o ht
  have hZU : Disjoint Z U := disjoint_left.mpr fun x hx hy => by
    have he := mem_wall.mp hy
    push_cast at he
    exact lt_irrefl _ (he ▸ (mem_ring.mp hx).1)
  have hZW : Disjoint Z W := disjoint_left.mpr fun x hx hy => by
    have he := mem_wall.mp hy
    push_cast at he
    exact lt_irrefl _ (he ▸ (mem_ring.mp hx).2)
  have hWU : Disjoint (Z ∪ W) U :=
    disjoint_union_left.mpr ⟨hZU,walls_disjoint o (by omega)⟩
  have hZV : Disjoint Z ∅ := disjoint_bot_right
  have hVU : Disjoint (Z ∪ ∅) U := by simpa only [union_empty] using hZU
  have hVW : Disjoint (Z ∪ ∅) W := by simpa only [union_empty] using hZW
  have hMid : wall o (16*t) ⊆ Z ∪ ∅ := by
    intro x hx
    rw [union_empty,mem_ring,mem_wall.mp hx]
    push_cast
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast ht
    constructor <;> linarith only [ht']
  have hs := free_split betaChi_pos.le (Ω := Ω) hMid
  have hl (i : ↥U) : (⟨i.val,hU.trans hS i.property⟩ : ↥Ω) ∈ inside Ω o (16*t) := by
    apply mem_inside.mpr
    rw [mem_wall.mp i.property]
    exact_mod_cast (show 8*t < 16*t by omega)
  have hr (i : ↥W) : (⟨i.val,hW.trans hS i.property⟩ : ↥Ω) ∉ inside Ω o (16*t) := by
    rw [mem_inside,mem_wall.mp i.property]
    exact_mod_cast (show ¬ 24*t < 16*t by omega)
  have h := free_bridge betaChi_pos.le (hZ.trans hS) (empty_subset Ω) (hU.trans hS) (hW.trans hS)
    hReg hZ (empty_subset S) hU hW hZU hZV hZW hVU hVW hWU hs hl hr (read Z σ) (read U σ) (read W σ)
  simp only [mean,combined] at h
  have he (v : Pattern 2 ∅) :
      cornerRatio ν betaChi hZU hZV hVU (read Z σ,read U σ,v) *
      cornerRatio ν betaChi hZW hZV hVW (read Z σ,read W σ,v) = 1 := by
    rw [corner_empty ν hZU hZV hVU,corner_empty ν hZW hZV hVW,one_mul]
  change cornerRatio ν betaChi hZU hZW hWU (read Z σ,read U σ,read W σ) =
    ∫ v, conditionalDensity ν betaChi hZV (read Z σ,v) *
      (cornerRatio ν betaChi hZU hZV hVU (read Z σ,read U σ,v) *
        cornerRatio ν betaChi hZW hZV hVW (read Z σ,read W σ,v)) ∂reference 2 ∅ at h
  simp_rw [he,mul_one] at h
  rw [conditional_mass ν hReg hZ (empty_subset S) hZV,corner_read] at h
  have hu : Z ∪ W ∪ U = S := by
    rw [union_assoc,union_comm W U]
    exact sdiff_union_of_subset (union_subset hU hW)
  rw [hu] at h
  change Rank.density (collarLaw Ω) S σ * Rank.density (collarLaw Ω) Z σ =
    Rank.density (collarLaw Ω) (Z ∪ U) σ * Rank.density (collarLaw Ω) (Z ∪ W) σ
  rw [law_eq_free Ω]
  exact (div_eq_iff (mul_pos (Rank.density_pos ν _ _) (Rank.density_pos ν _ _)).ne').mp h |>.trans (one_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
