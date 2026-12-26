module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word.Site.Finite

/-! Both neutral-group bounds on the full lattice. Each finite graph
uses a common retraction for all the positions. For a fixed word it
eventually agrees with the original charge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word

open Filter NonGaussian StatisticalMechanics
open NonGaussian.Bridge NonGaussian.Bridge.Arm
open NonGaussian.Threshold (betaChi_pos free_at_chi)

theorem site {ν : State} (hν : IsFreeBoundaryState betaChi ν)
    (p n a b : List Site) (he : a.length = b.length) :
    Bound (siteMoment ν) p n a b := by
  let A (Λ : Finset Site) : Stable.Data Site := if h0 : (0 : Site) ∈ Λ then
    fun l m => onGraph (freeGraph betaChi_pos.le Λ) (l.map (retract h0)) (m.map (retract h0))
    else 0
  have h0 : ∀ᶠ Λ : Finset Site in atTop, (0 : Site) ∈ Λ :=
    (eventually_ge_atTop ({0} : Finset Site)).mono fun _ hl => hl (Finset.mem_singleton_self _)
  refine Bound.of_tendsto (A := A) (L := atTop) ?_ ?_
  · filter_upwards [h0] with Λ hΛ
    rw [show A Λ = _ from dite_eq_left hΛ]
    exact Bound.pull (retract hΛ) (finite (freeGraph betaChi_pos.le Λ) _ _ _ _ (by
      simpa only [List.length_map] using he))
  · intro l m
    rw [siteMoment_real hν, siteMoment_re, free_unique hν free_at_chi]
    refine (tendsto_readCharge betaChi_pos.le (labels l / labels m)).ofReal.congr' ?_
    filter_upwards [h0, ((local_labels l).div (local_labels m)).finite betaChi_pos.le]
      with Λ hΛ hf
    rw [show A Λ = _ from dite_eq_left hΛ, ← hf hΛ, map_div, relabel_labels, relabel_labels]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Word
