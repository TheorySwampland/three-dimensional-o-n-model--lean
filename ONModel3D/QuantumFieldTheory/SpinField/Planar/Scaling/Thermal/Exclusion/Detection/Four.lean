module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Geometry

/-! A second active component of any one sign forces three crossings
of every subband on the side reached by that component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Delete (Crossing through)
open Delete.Bond (rim signed_along)

variable {B K n : ℕ} {e : Bool} {ω : Sample} {p : Wall.Pair} {k : Leg} {x y : Site}

private theorem side_of_rim (hg : Geometry p B K n) (hy : y ∈ rim (active B K n e)) :
    ‖y‖ ≤ left B K n e ∨ right B K n e ≤ ‖y‖ := by
  have aux (z : Site) (hz : z ∉ active B K n e) (hd : ‖z - y‖ = 1) :
      ‖y‖ ≤ left B K n e ∨ right B K n e ≤ ‖y‖ := by
    rw [Wall.mem_active hg.size hg.fits] at hz
    unfold left right
    by_contra! h
    apply hz
    constructor
    · linarith only [h.1, hd, norm_sub_norm_le y z, norm_sub_rev y z]
    · linarith only [h.2, hd, norm_sub_norm_le z y]
  obtain ⟨_, f, h⟩ := hy
  have hd : ‖target f - f.1‖ = 1 := by
    rw [target, add_sub_cancel_left, Pi.norm_single, norm_one]
  rcases h with ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · exact aux _ hn hd
  · exact aux _ hn ((norm_sub_rev _ _).trans hd)

theorem active_covers (hg : Geometry p B K n)
    (hx : x ∈ (record (active B K n e) (scale B K e) n ω).active k) :
    ∃ side, Covers B K n e side ω k.1 x := by
  obtain ⟨hm, _, y, hy, he⟩ := hx
  obtain ⟨hl, hu⟩ := mem_sites.mp hm
  rcases side_of_rim hg hy with h | h
  · exact ⟨false, y, x, h, hl, (label_eq.mpr he).symm, rfl⟩
  · exact ⟨true, x, y, by simpa [start, mul_assoc] using hu, h, rfl, (label_eq.mpr he).symm⟩

private theorem different {D : Finset Site} (hs : Coherent ω)
    (hx : signed k x ω.1) (hy : signed (k.1, !k.2) y ω.1) :
    labels D ω k.1 x ≠ labels D ω k.1 y := by
  intro he
  have hj := (signed_along hs he).mp hx
  cases h : k.2 <;> simp [signed, h] at hj hy <;> exact (lt_asymm hj hy)

private theorem three_spans {D : Finset Site} {i : Fin 2} {z : Site}
    {t L : ℕ} {a b : ℝ} (h : Slice D a b t L)
    (hx : Span D ω i a b x) (hy : Span D ω i a b y) (hz : Span D ω i a b z)
    (hxy : labels D ω i x ≠ labels D ω i y)
    (hxz : labels D ω i x ≠ labels D ω i z)
    (hyz : labels D ω i y ≠ labels D ω i z) : ω ∈ three t L i := by
  refine h.three_of_span (z := ![x, y, z]) ?_ ?_
  · intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  · intro j k hjk
    fin_cases j <;> fin_cases k <;>
      first | exact (hjk rfl).elim | exact hxy | exact hxz | exact hyz |
        exact hxy.symm | exact hxz.symm | exact hyz.symm

/-- A single successful inspection in each direction and colour suffices. -/
theorem four_of_clear (hg : Geometry p B K n) (hs : Coherent ω)
    (hc : ∀ k, Crossing B K n k ω)
    (h : ∀ (i : Fin 2) (side : Bool), ∃ t L, Slice (active B K n e)
      (start B K n e side) (stop B K n e side) t L ∧ ω ∉ three t L i) :
    ω ∈ Wall.four Prod.fst (record (active B K n e) (scale B K e) n) := by
  choose z hz ha using fun k => spanning hg hs (hc k) e
  have unique (k : Leg) (x : Site)
      (hx : x ∈ (record (active B K n e) (scale B K e) n ω).active k) :
      labels (active B K n e) ω k.1 x = labels (active B K n e) ω k.1 (z k) := by
    by_contra hn
    obtain ⟨side, hside⟩ := active_covers hg hx
    obtain ⟨t, L, hslice, hnot⟩ := h k.1 side
    let m : Leg := (k.1, !k.2)
    exact hnot (three_spans hslice hside (ha k side) (ha m side) hn
      (different hs hx.2.1 (hz m)) (different hs (hz k) (hz m)))
  intro k
  have present : ∃ x, x ∈ (record (active B K n e) (scale B K e) n ω).active k := by
    obtain ⟨u, hu, v, hv, _⟩ := through hg (Finset.Subset.refl _) hs (hc k)
    cases e
    · exact ⟨u, hu⟩
    · exact ⟨v, hv⟩
  obtain ⟨x, hx⟩ := present
  exact ⟨x, hx, fun y hy => (unique k y hy).trans (unique k x hx).symm, hx.2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
