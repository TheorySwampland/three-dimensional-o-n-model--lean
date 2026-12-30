module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tile.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Inside

/-! Changing one complete cell affects only one translated block
of fine letters. The elementary lower bound pays one cell volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Reference
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group grid)
open Meet.Reading (project)
open Critical.Cut (box_subset)
open UniqueCFT.Report (Law)
open Carrier.Balance
open Real (log)
open scoped Classical

namespace Tile

variable {A B U Θ : Type} {m r n R R' : ℕ}

open StatisticalMechanics (mem_move)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {y z : Sample A U n r} {i : ↥(box r)} {h : combine r m ≤ n}

def zone (m : ℕ) (i : Site) := StatisticalMechanics.move (width m • i) (box m)

theorem fits (h : combine r m ≤ n) (i : ↥(box r)) : zone m i.val ⊆ box n := by
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
  exact box_subset h (grid r m (i,⟨k,hk⟩)).property

theorem retains (he : (record h z).2 = (record h y).2)
    (hk : ∀ k, k ≠ i → (record h z).1 k = (record h y).1 k) :
    project (sdiff_subset : box n \ zone m i.val ⊆ box n) y.1 = project sdiff_subset z.1 := by
  funext j
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp j.property
  by_cases hc : j.val ∈ box (combine r m)
  · obtain ⟨⟨k,d⟩,hd⟩ := (grid r m).surjective ⟨j.val,hc⟩
    have hh : width m • k.val + d.val = j.val := congrArg Subtype.val hd
    have hm : k ≠ i := by
      rintro rfl
      apply hj'
      rw [← hh]
      exact (mem_move _ _).mpr d.property
    let u := grid r m (k,d)
    have hu : (⟨j.val,hj⟩ : ↥(box n)) = ⟨u.val,box_subset h u.property⟩ := Subtype.ext hh.symm
    change y.1 ⟨j.val,hj⟩ = z.1 ⟨j.val,hj⟩
    rw [hu]
    exact (congrFun (congrArg Prod.fst (hk k hm)) d).symm
  exact (congrFun he ⟨j.val,mem_sdiff.mpr ⟨hj,hc⟩⟩).symm

variable [MeasurableSpace A] [MeasurableSingletonClass A] {p : Letters A} {κ : ℝ}

theorem lower_fine (hκ : 0 < κ) (hp : Lower p κ)
    (he : (record h z).2 = (record h y).2)
    (hk : ∀ k, k ≠ i → (record h z).1 k = (record h y).1 k) :
    κ ^ (box m).card * entries p (box n) y.1 ≤ entries p (box n) z.1 := by
  have hy := (Carrier.inside_bounds hκ hp (fits h i) y.1).2
  have hz := (Carrier.inside_bounds hκ hp (fits h i) z.1).1
  rw [Carrier.inside,retains he hk] at hy
  rw [Carrier.inside,show (zone m i.val).card = (box m).card by rw [zone,StatisticalMechanics.move,card_map]] at hz
  have hu := Meet.Reading.positive hp hκ _ (project (sdiff_subset : box n \ zone m i.val ⊆ box n) z.1)
  exact (mul_le_mul_of_nonneg_left ((div_le_one hu).mp hy) (pow_pos hκ _).le).trans
    ((le_div_iff₀ hu).mp hz)

end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
