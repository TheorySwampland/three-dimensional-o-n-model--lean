module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Reset.Record

/-! On a coherent four-label sample the ordinary one-label reset and
the uncoloured assignment give the same score on the detector window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

namespace Reset

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample rim signed record labels label_eq restrict)
open Colour (Leg)
open Wall (Detector)
open XY.Current (internalBonds mem_internal)
open Stress.Fixed.Gap.Arm (BondState connected)
open Stress.Fixed.Gap.Arm.Band (refl symm trans)
open scoped Classical Topology

variable {A Λ : Finset Site} {w : BondState A} {ω : Sample} {σ : SpinConfiguration 2}
  {x y z : Site} {k : Leg} {i : Fin 2} {t : ℝ} {n : ℕ}
open Wall (active scale Geometry representative)

variable {B K : ℕ} {p : Wall.Pair}

/-- No cluster entirely confined to a single detector site can touch a rim. -/
theorem away (hg : Geometry p B K n) (e : Bool) (x : Site)
    (hx : x ∈ sites (scale B K e) n) : x ∉ rim (active B K n e) := by
  obtain ⟨hl,hu⟩ := mem_sites.mp hx
  have hb : (2 : ℝ) ≤ B := by
    have := hg.collar
    exact_mod_cast (by omega : 2 ≤ B)
  have ht : 0 ≤ scale B K e := by
    cases e
    · exact (Ring.inner_pos hg.collar hg.size).le
    · exact zero_le_one
  have hs := mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)
  have stay (y : Site) (hy : ‖x - y‖ = 1) : y ∈ active B K n e := by
    rw [Wall.mem_active hg.size hg.fits]
    constructor
    · linarith only [hl, div_le_div_of_nonneg_left hs zero_lt_two hb, norm_sub_norm_le x y, hy]
    · linarith only [hu, mul_le_mul_of_nonneg_right hb hs, norm_sub_norm_le y x,
        norm_sub_rev x y, hy]
  rintro ⟨_, f, hf⟩
  have hd : ‖target f - f.1‖ = 1 := by
    rw [target, add_sub_cancel_left, Pi.norm_single, norm_one]
  rcases hf with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact h (stay _ ((norm_sub_rev _ _).trans hd))
  · exact h (stay _ hd)

private theorem nonzero (hs : Coherent ω) (hx : x ∉ rim A)
    (h : Hit (restrict A ω) i x) : (ω.1 x).val i ≠ 0 := by
  obtain ⟨y,hy,he⟩ := h
  intro hz
  have hstep (e : ↥(internalBonds A)) (hu : restrict A ω i e = true) :
      e.val.1 = x ↔ target e.val = x := by
    have hp := hs i e.val hu
    constructor
    · intro h
      rw [h,hz,zero_mul] at hp
      exact hp.false.elim
    · intro h
      rw [h,hz,mul_zero] at hp
      exact hp.false.elim
  have heq := (Stress.Fixed.Gap.Arm.Band.preserve (P := fun z => z = x) hstep he).mp rfl
  exact hx (heq ▸ hy)

theorem two_of_four (hs : Coherent ω) (ha : ∀ x ∈ sites t n, x ∉ rim A)
    (hf : ω ∈ Wall.four Prod.fst (record A t n)) (i : Fin 2) :
    Two (restrict A ω) i t n := by
  obtain ⟨x, hx, hu, _⟩ := hf (i,false)
  obtain ⟨y, hy, hv, _⟩ := hf (i,true)
  refine ⟨x,hx.1,y,hy.1,hx.2.2,hy.2.2,?_⟩
  intro z hz hh
  rcases (nonzero hs (ha z hz) hh).lt_or_gt with h | h
  · exact .inl (label_eq.mp (hu z ⟨hz,h,hh⟩))
  · exact .inr (label_eq.mp (hv z ⟨hz,h,hh⟩))

private theorem hidden (hs : Coherent ω) (hx : x ∈ sites t n)
    (hz : representative (record A t n ω) ω.1 k z) :
    force (restrict A ω) k ω.1 x k.1 =
      (Wall.reset (record A t n ω) k z ω.1 x).val k.1 := by
  rw [Wall.reset_hidden]
  change _ = if labels A ω k.1 x = labels A ω k.1 z then _ else _
  by_cases he : labels A ω k.1 x = labels A ω k.1 z
  · have hh := Hit.of_connected (show Hit (restrict A ω) k.1 z from hz.1.2.2) (label_eq.mp he)
    have hu := (Delete.Bond.signed_along (k := k) hs he).mpr hz.1.2.1
    cases h : k.2
    · simp [signed,h] at hu
      simp [force,he,hh,h,abs_of_neg hu]
    · simp [signed,h] at hu
      simp [force,he,hh,h,abs_of_pos hu]
  · by_cases hh : Hit (restrict A ω) k.1 x
    · have hu : ¬ signed k x ω.1 := fun h => he (hz.2.1 x ⟨hx,h,hh⟩)
      cases h : k.2
      · simp [signed,h] at hu
        simp [force,he,hh,h,abs_of_nonneg hu]
      · simp [signed,h] at hu
        simp [force,he,hh,h,abs_of_nonpos hu]
    · simp [force,he,hh]

theorem error_subset (hs : Coherent ω) (ha : ∀ x ∈ sites t n, x ∉ rim A)
    {D : Detector} (h : ω ∈ D.error Prod.fst (record A t n) t n k) :
    ω ∈ event A D k t n := by
  obtain ⟨hf,z,hz,he⟩ := h
  refine ⟨two_of_four hs ha hf k.1,?_⟩
  have hh (x) (hx : x ∈ sites t n) (j : Fin 2) :
      force (restrict A ω) k ω.1 x j =
        (Wall.reset (record A t n ω) k z ω.1 x).val j := by
    by_cases hj : j = k.1
    · subst j
      exact hidden hs hx hz
    · simp [force,hj,Wall.reset_other _ _ _ _ _ hj]
  rw [score_eq hh]
  exact he

end Reset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
