module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Transfer

/-! # A step costs at most two straight bands

The short test is entirely on the side where the level has
already changed. After moving its sites to the new buffers, the
long test sees level zero on both margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u : ℝ} {F : Frame} {g : ℝ → ℝ}

theorem split_zone (F : Frame) : Disjoint F.lower F.upper :=
  disjoint_left.mpr fun z hu hv =>
    (show F.y z < F.graph (F.x z) from hu.1.2).not_ge hv.1.2

theorem broad_price (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Test F) (hc : |c| ≤ 4*F.e)
    (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c) :
    price S F.band ((F.lower \ (relay F c).flatBand) ∪ below F c)
      ((F.upper \ (relay F c).flatBand) ∪ above F c) ≤ (broad F).flatReading S := by
  have hm := h.regular.measurable
  have hq := (relay F c).window_flatBand
  have ha : Disjoint F.band F.lower := disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hb : Disjoint F.band F.upper := disjoint_left.mpr fun _ hx hy => hy.2 hx
  have hd := split_zone F
  have hu : Disjoint F.band (relay F c).flatBand :=
    (relay_outside F c).symm.mono_right inter_subset_left
  have hva : below F c ⊆ (relay F c).flatBand := inter_subset_left
  have hvb : above F c ⊆ (relay F c).flatBand := inter_subset_left
  have hsep := below_above F c
  refine compare hs he (F.window_band hm) (broad F).window_flatBand
    (((F.window_lower hm).sdiff hq).union (window_below ..))
    (((F.window_upper hm).sdiff hq).union (window_above ..))
    (broad F).window_flatLower (broad F).window_flatUpper
    (by grind) (by grind) (by grind)
    (disjoint_left.mpr fun _ hx hy => hy.2 hx)
    (disjoint_left.mpr fun _ hx hy => hy.2 hx)
    (broad_covers h) ?_ (main_lower h hc hg) (main_upper h hc hg)
  intro z hz
  have ht := partition F (broad_zone F hz.1)
  have hv := relay_split F c
  grind

theorem relay_price (hs : Submodular S) (h : Test F) (hc : |c| ≤ 4*F.e)
    (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c) :
    price S (relay F c).flatBand (F.lower \ (relay F c).flatBand)
      (F.upper \ (relay F c).flatBand) ≤ (relay F c).flatReading S := by
  have hm := h.regular.measurable
  have hq := (relay F c).window_flatBand
  exact add_le_add
    (forward hs hq (relay F c).window_flatLower ((F.window_lower hm).sdiff hq)
      (relay_lower h hc hg) (disjoint_left.mpr fun _ hx hy => hy.2 hx))
    (forward hs hq (relay F c).window_flatUpper ((F.window_upper hm).sdiff hq)
      (relay_upper h hc hg) (disjoint_left.mpr fun _ hx hy => hy.2 hx))

theorem pair (hs : Submodular S) (he : ExteriorMonotone S)
    (h : Test F) (hc : |c| ≤ 4*F.e)
    (hg : ∀ x, F.graph x = if x < 2*F.R/3 then 0 else c) :
    F.reading S ≤ (broad F).flatReading S + (relay F c).flatReading S := by
  have hm := h.regular.measurable
  exact (transfer hs he (F.window_band hm) (relay F c).window_flatBand
    (F.window_lower hm) (F.window_upper hm) (window_below ..) (window_above ..)
    (disjoint_left.mpr fun _ hx hy => hy.2 hx)
    (disjoint_left.mpr fun _ hx hy => hy.2 hx) (split_zone F)
    (covered h hc) (relay_split F c) (below_above F c)).trans
      (add_le_add (broad_price hs he h hc hg) (relay_price hs h hc hg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat
end
