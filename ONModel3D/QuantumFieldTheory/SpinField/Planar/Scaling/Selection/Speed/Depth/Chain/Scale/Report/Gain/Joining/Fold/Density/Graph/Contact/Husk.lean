module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Limb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Read

/-! The masked point and the projected front read as the actual husk and stem of the old diagram. No invariance under a change of scale is used here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Reconcile.Dynamic (state)
open Room (ClearAt leafAt)

variable [Fintype κ] (b : Book κ) (L : Space J →ₗ[J] J)
    (G : Sphere → Matrix κ κ J)
    {F} {O : Flow.Family} {g : Sphere} {N : Tuning κ}
    (hf : Fit F) (hc : ClearAt F O g)
    (u : Column J) (ha : Room.Ample F N F.bound)

local notation "V" => reader b L G hf hc

include ha

theorem point_read (c : Fin 2) (n : ℕ) :
    L (state b L G F (F.husk N ((O,g,c),n))) =
      exterior F b L G V g n (Flow.Mark.word J (leafAt F N (F.sink n g) c)) := by
  have hs := Room.power_bottom hc.power n
  rw [exterior,LinearMap.comp_apply,through_apply]
  exact attach_plain b L G hf hc n
    ⟨Room.leaf_proper N hs c,hs,ha.margins.leaf_inside hf _ c⟩ (fun _ => rfl)
    (ha.margins.husk_proper hf hc c n) (ha.margins.husk_eq O g c n)

theorem husk_read (hz : ∀ q d, u.point q d = Flow.Mark.word J (leafAt F N q d))
    (n : ℕ) (d : Fin 2) :
    husk F b L G V u g n d =
      factor F u.ratio g n * L (state b L G F (F.husk N ((O,g,d),n))) := by
  rw [point_read b L G hf hc ha,husk,hz]
  rfl

theorem stem_read (he : F.ends = b.ends) (hp : Flow.Slot.Placement F (1/3))
    (c : Fin 2) (n : ℕ) (i : κ) :
    stem F b L G V u g n i =
      factor F u.ratio g (n+1) * ∑ k, F.ends.right i k •
        L (state b L G F (F.stem N k ((O,g,c),n))) := by
  have h (s : Sphere) : b.front J s i =
      ∑ k, algebraMap ℝ J (F.ends.right i k) •
        Flow.Mark.word J ((F.ends.inner k).at F.ends.unit s) := by
    rw [he,b.front_eq]
  rw [stem,h,map_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun k _ => ?_)
  rw [map_smul,smul_eq_mul]
  simp only [Frame.stem,ha.margins.core_eq,Algebra.smul_def]
  rw [arm b L G hf hc hp k n ha,exterior,LinearMap.comp_apply,through_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
