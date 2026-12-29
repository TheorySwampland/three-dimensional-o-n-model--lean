module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Empirical.Separator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Rank.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! A single annular module has uniform conditional rank under
its genuine finite free Gibbs law, with the full true-plane report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical

open StatisticalMechanics StatisticalMechanics.PhaseDiagram MeasureTheory Finset Filter
open StatisticalMechanics.LayerBridge.Surface (InRegion)
open StatisticalMechanics.LayerBridge.Exterior (read)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Recovery.Block.Compact.Cut (thick mem_thick neighborhood_thick)
open Stress.Fixed.Construction.Displacement.Report.Layer (cmi)
local notation "collarLaw" => Recovery.Block.Compact.Cut.law

theorem law_eq_free (Ω : Finset Site) : collarLaw Ω = XY.freeLaw betaChi Ω := by
  rw [Recovery.Block.Compact.Cut.law,XY.freeLaw,Stress.Fixed.Construction.ContactGrid.aligned_exterior]

theorem collar_region (o : Site) {t : ℕ} (ht : 1 ≤ t) :
    InRegion betaChi (zone o t) (collarLaw (collar o t)) := by
  have he : thick (zone o t) 0 = zone o t := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,hxy⟩ := mem_thick.mp hx
      have hz : dist x y = 0 := le_antisymm (by simpa only [Nat.cast_zero] using hxy) dist_nonneg
      simpa only [dist_eq_zero.mp hz] using hy
    · intro hx
      exact mem_thick.mpr ⟨x,hx,by simp⟩
  have hn := neighborhood_thick (U := zone o t) (r := 0) (t := 2*t) (by omega)
  rw [he] at hn
  exact (FreeExterior.finite (Subset.refl (collar o t)) (Stress.Fixed.exterior 0)).region hn

theorem walls_disjoint (o : Site) {r s : ℕ} (h : r ≠ s) :
    Disjoint (wall o r) (wall o s) := by
  refine disjoint_left.mpr fun x hx hy => h ?_
  exact_mod_cast (mem_wall.mp hx).symm.trans (mem_wall.mp hy)

theorem report_inner (o : Site) (t : ℕ) :
    Disjoint (planeRecord o t) (wall o (8*t)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hlow := (mem_filter.mp hx).2.2.1
  have he := mem_wall.mp hy
  push_cast at he
  exact (lt_irrefl _ (he ▸ hlow))

theorem report_outer (o : Site) (t : ℕ) :
    Disjoint (planeRecord o t) (wall o (24*t)) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have hhigh := (mem_filter.mp hx).2.2.2
  have he := mem_wall.mp hy
  push_cast at he
  exact (lt_irrefl _ (he ▸ hhigh))

theorem endpoints_disjoint (o : Site) {t : ℕ} (ht : 1 ≤ t) :
    Disjoint (planeRecord o t ∪ wall o (24*t)) (wall o (8*t)) :=
  disjoint_union_left.mpr ⟨report_inner o t,walls_disjoint o (by omega)⟩

def annularRatio (o : Site) {t : ℕ} (ht : 1 ≤ t) :
    C(Pattern 2 (planeRecord o t) × Pattern 2 (wall o (8*t)) × Pattern 2 (wall o (24*t)),ℝ) :=
  cornerRatio (collarLaw (collar o t)) betaChi (report_inner o t) (report_outer o t) (endpoints_disjoint o ht)

def AnnularRank (C η : ℝ) (o : Site) {t : ℕ} (ht : 1 ≤ t) : Prop :=
  ∃ (f : Fin (count C η) → Pattern 2 (planeRecord o t) × Pattern 2 (wall o (8*t)) → ℝ)
    (g : Fin (count C η) → Pattern 2 (planeRecord o t) × Pattern 2 (wall o (24*t)) → ℝ),
    (∀ i, Measurable (f i)) ∧ (∀ i, Measurable (g i)) ∧
    (∀ i x, 0 ≤ f i x ∧ f i x ≤ threshold C η) ∧
    (∀ i x, 0 ≤ g i x ∧ g i x ≤ threshold C η) ∧
    (∫ σ, |1 - (∑ i, f i (read (planeRecord o t) σ,read (wall o (8*t)) σ) *
      g i (read (planeRecord o t) σ,read (wall o (24*t)) σ)) /
      annularRatio o ht (read (planeRecord o t) σ,read (wall o (8*t)) σ,read (wall o (24*t)) σ)|
      ∂(collarLaw (collar o t)).toMeasure) ≤ η

theorem collar_rank_of_information {C η : ℝ} (hη : 0 < η) (o : Site) {t : ℕ} (ht : 1 ≤ t)
    (h₁ : cmi (collarLaw (collar o t)) (planeRecord o t) (wall o (8*t)) (wall o (16*t)) ≤ C)
    (h₂ : cmi (collarLaw (collar o t)) (planeRecord o t) (wall o (16*t)) (wall o (24*t)) ≤ C) :
    AnnularRank C η o ht := by
  let Ω := collar o t
  let S := zone o t
  let Z := planeRecord o t
  let U := wall o (8*t)
  let T := wall o (16*t)
  let W := wall o (24*t)
  let V := T \ Z
  have hZ : Z ⊆ S := planeRecord_subset o t
  have hU : U ⊆ S := wall_subset_zone (by omega) (by omega)
  have hT : T ⊆ S := wall_subset_zone (by omega) (by omega)
  have hW : W ⊆ S := wall_subset_zone (by omega) (by omega)
  have hV : V ⊆ S := sdiff_subset.trans hT
  have hS : S ⊆ Ω := zone_subset_collar o t
  have hReg : InRegion betaChi S (XY.freeLaw betaChi Ω) := by
    rw [← law_eq_free]
    exact collar_region o ht
  have hZU : Disjoint Z U := report_inner o t
  have hZW : Disjoint Z W := report_outer o t
  have hZV : Disjoint Z V := disjoint_sdiff
  have hVT : V ⊆ T := sdiff_subset
  have hVU : Disjoint (Z ∪ V) U :=
    disjoint_union_left.mpr ⟨hZU,(walls_disjoint o (show 16*t ≠ 8*t by omega)).mono_left hVT⟩
  have hVW : Disjoint (Z ∪ V) W :=
    disjoint_union_left.mpr ⟨hZW,(walls_disjoint o (show 16*t ≠ 24*t by omega)).mono_left hVT⟩
  have hWU : Disjoint (Z ∪ W) U := endpoints_disjoint o ht
  have he : Z ∪ V = Z ∪ T := by
    ext x
    change x ∈ Z ∪ (T \ Z) ↔ x ∈ Z ∪ T
    simp only [mem_union,Finset.mem_sdiff]
    tauto
  have hf : T ⊆ Z ∪ V := he ▸ subset_union_right
  have hsplit := free_split betaChi_pos.le (Ω := Ω) hf
  have hleft (i : ↥U) : (⟨i.val,hU.trans hS i.property⟩ : ↥Ω) ∈ inside Ω o (16*t) := by
    apply mem_inside.mpr
    rw [mem_wall.mp i.property]
    exact_mod_cast (show 8*t < 16*t by omega)
  have hright (i : ↥W) : (⟨i.val,hW.trans hS i.property⟩ : ↥Ω) ∉ inside Ω o (16*t) := by
    rw [mem_inside,mem_wall.mp i.property]
    exact_mod_cast (show ¬ 24*t < 16*t by omega)
  have hinfo (Q : Finset Site) :
      cmi (collarLaw Ω) Z Q V = cmi (collarLaw Ω) Z Q T := by
    unfold cmi
    rw [union_right_comm Z Q V,union_right_comm Z Q T,he]
  have h₁' : cmi (XY.freeLaw betaChi Ω) Z U V ≤ C := by
    rw [← law_eq_free,hinfo]
    exact h₁
  have h₂' : cmi (XY.freeLaw betaChi Ω) Z W V ≤ C := by
    rw [← law_eq_free,hinfo]
    calc
      _ = cmi (collarLaw Ω) Z T W := by unfold cmi; rw [union_right_comm Z W T]; ring
      _ ≤ _ := h₂
  have hp := free_rank betaChi_pos.le (hZ.trans hS) (hV.trans hS) (hU.trans hS) (hW.trans hS)
    hReg hZ hV hU hW hZU hZV hZW hVU hVW hWU hsplit hleft hright hη h₁' h₂'
  unfold AnnularRank annularRatio
  rw [law_eq_free]
  exact hp

/-- Original finite free annuli have ranks and coefficient bounds
depending only on the information constant and the requested error. -/
theorem collar_rank {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop, ∀ (o : Site) (ht : 1 ≤ t), AnnularRank C η o ht := by
  obtain ⟨C,hC,h⟩ := wall_information hν
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with t hh o ht
  have hJ := planeRecord_rectangles o ht
  exact collar_rank_of_information hη o ht
    (hh o (R := 8*t) (R' := 16*t) (by omega) (by omega) (by omega) _ (planeRecord_subset o t) hJ)
    (hh o (R := 16*t) (R' := 24*t) (by omega) (by omega) (by omega) _ (planeRecord_subset o t) hJ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Rank.Empirical
end
