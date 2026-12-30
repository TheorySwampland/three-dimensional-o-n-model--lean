module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Order.Cone
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! A cut through the order leaves a suffix of cells. Summing the
differences between consecutive suffixes recovers any set function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical

variable {u t m n R : ℕ} {i j v : Site}

variable {S : Finset Site}

/-- An initial segment of the cells in the interior. -/
def Stage (u t : ℕ) (S : Finset Site) : Prop :=
  S ⊆ box u ∧ ∀ i ∈ S, ∀ j ∈ box u, rank u t j < rank u t i → j ∈ S

theorem stage_full (u t : ℕ) : Stage u t (box u) := ⟨le_rfl,fun _ _ _ h _ => h⟩

theorem Stage.last (h : Stage u t S) (hS : S.Nonempty) (hu : u ≤ R) :
    ∃ i ∈ S, Stage u t (S.erase i) ∧
      (∀ j ∈ S.erase i, rank u t j < rank u t i) ∧
      (future R u t i).erase i = box u \ S := by
  obtain ⟨i,hi,hmax⟩ := S.exists_max_image (rank u t) hS
  have hb (j : Site) (hj : j ∈ S.erase i) : rank u t j < rank u t i :=
    lt_of_le_of_ne (hmax j (mem_erase.mp hj).2) fun he => (mem_erase.mp hj).1 ((rank_injective u t) he)
  refine ⟨i,hi,⟨(erase_subset _ _).trans h.1,?_⟩,hb,?_⟩
  · intro v hv w hw he
    have hlt := he.trans (hb _ hv)
    exact mem_erase.mpr ⟨fun hwi => hlt.ne (congrArg _ hwi),h.2 i hi w hw hlt⟩
  ext j
  rw [mem_future_erase,mem_sdiff]
  constructor
  · intro hj
    exact ⟨future_inside R t (h.1 hi) (mem_future.mpr ⟨hj.1,hj.2.le⟩),
      fun hm => hj.2.not_ge (hmax j hm)⟩
  intro hj
  refine ⟨Critical.Cut.box_subset hu hj.1,lt_of_not_ge fun he => hj.2 ?_⟩
  rcases he.eq_or_lt with he | he
  · exact (rank_injective _ _ he).symm ▸ hi
  exact h.2 i hi j hj.1 he

/-- Sum increments over the sites of a subregion, in the induced order. -/
theorem sum_increment (u t : ℕ) (F : Finset Site → ℝ) (hF : F ∅ = 0)
    {B : Finset Site} (hB : B ⊆ box R) :
    (∑ i ∈ B, (F (B ∩ future R u t i) - F ((B ∩ future R u t i).erase i))) = F B := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    rcases B.eq_empty_or_nonempty with rfl | hn
    · rw [sum_empty,hF]
    obtain ⟨i,hi,hmin⟩ := B.exists_min_image (rank u t) hn
    have he : B ∩ future R u t i = B :=
      inter_eq_left.mpr fun j hj => mem_future.mpr ⟨hB hj,hmin j hj⟩
    have hs (j : Site) (hj : j ∈ B.erase i) :
        B ∩ future R u t j = B.erase i ∩ future R u t j := by
      have hh : i ∉ future R u t j := fun hf =>
        (mem_erase.mp hj).1 ((rank_injective _ _) (le_antisymm (mem_future.mp hf).2
          (hmin j (mem_erase.mp hj).2)))
      ext v
      rw [mem_inter,mem_inter,mem_erase]
      exact ⟨fun h => ⟨⟨fun he => hh (he ▸ h.2),h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩
    rw [← add_sum_erase B _ hi,he,sum_congr rfl fun j hj => by rw [hs j hj],
      ih (B.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hB),sub_add_cancel]

theorem sum_increment_full (u t : ℕ) (F : Finset Site → ℝ) (hF : F ∅ = 0)
    {B : Finset Site} (hB : B ⊆ box R) :
    (∑ i ∈ box R, (F (B ∩ future R u t i) - F ((B ∩ future R u t i).erase i))) = F B := by
  refine Eq.trans (sum_subset hB ?_).symm (sum_increment u t F hF hB)
  intro i _ hi
  rw [erase_eq_of_notMem (show i ∉ B ∩ future R u t i from fun h => hi (mem_inter.mp h).1),sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
