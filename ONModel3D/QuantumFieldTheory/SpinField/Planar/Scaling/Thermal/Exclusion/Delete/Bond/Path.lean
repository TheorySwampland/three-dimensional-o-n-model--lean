module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond.Endpoint

/-! A crossing of the large annulus visits every intermediate window.
Starting at that visit, the first exit from a local annulus supplies a
path to its rim using only the local bonds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond

open StatisticalMechanics PhaseDiagram
open Stress.Fixed.Gap
open Colour (Leg)
open XY.Current (internalBonds mem_internal)

variable {A D : Finset Site} {ω : Sample} {i : Fin 2} {k : Leg}
  {x y z : Site} {n : ℕ} {t : ℝ}

private theorem along {P : Site → Prop} (h : labels D ω i x = labels D ω i y)
    (hs : ∀ e : LatticeBond, e ∈ internalBonds D → ω.2 i e = true →
      (P e.1 ↔ P (target e))) : P x ↔ P y := by
  rw [label_eq] at h
  induction h with
  | rel a b h =>
    obtain ⟨e, he, rfl, rfl⟩ := h
    exact hs e.val e.property he
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ hab hbc => exact hab.trans hbc

theorem edge {e : LatticeBond} (he : e ∈ internalBonds A) (h : ω.2 i e = true) :
    labels A ω i e.1 = labels A ω i (target e) :=
  label_eq.mpr (.rel _ _ ⟨⟨e, he⟩, h, rfl, rfl⟩)

theorem exit (hz : z ∈ A) (hy : y ∉ A) (hzy : labels D ω i z = labels D ω i y) :
    ∃ w ∈ rim A, Arm.connected (restrict A ω) i z w := by
  by_contra h
  let P (x : Site) := x ∈ A ∧ labels A ω i z = labels A ω i x
  have stay (e : LatticeBond) (_ : e ∈ internalBonds D) (he : ω.2 i e = true) :
      P e.1 ↔ P (target e) := by
    constructor
    · rintro ⟨hu, hu'⟩
      have hv : target e ∈ A := by
        by_contra hn
        exact h ⟨_, ⟨hu, e, .inl ⟨rfl, hn⟩⟩, label_eq.mp hu'⟩
      exact ⟨hv, hu'.trans (edge (mem_internal.mpr ⟨hu, hv⟩) he)⟩
    · rintro ⟨hv, hv'⟩
      have hu : e.1 ∈ A := by
        by_contra hn
        exact h ⟨_, ⟨hv, e, .inr ⟨rfl, hn⟩⟩, label_eq.mp hv'⟩
      exact ⟨hu, hv'.trans (edge (mem_internal.mpr ⟨hu, hv⟩) he).symm⟩
  exact hy (((along (P := P) hzy stay).mp ⟨hz, rfl⟩).1)

theorem visit (ht : 1 ≤ t * n) (hx : ‖x‖ ≤ t * n) (hy : t * n < ‖y‖)
    (hxy : labels D ω i x = labels D ω i y) :
    ∃ z ∈ sites t n, labels D ω i z = labels D ω i x := by
  by_contra h
  let P (z : Site) := labels D ω i z = labels D ω i x ∧ ‖z‖ ≤ t * n
  have step (u v : Site) (huv : labels D ω i u = labels D ω i v)
      (hd : ‖v - u‖ = 1) (hu : P u) : P v := by
    have hv := huv.symm.trans hu.1
    refine ⟨hv, le_of_not_gt fun hgt => h ⟨v, mem_sites.mpr ⟨?_, ?_⟩, hv⟩⟩
    · linarith only [ht, hgt]
    · linarith only [ht, hu.2, norm_sub_norm_le v u, hd]
  have stay (e : LatticeBond) (he : e ∈ internalBonds D) (ho : ω.2 i e = true) :
      P e.1 ↔ P (target e) := by
    have hd : ‖target e - e.1‖ = 1 := by
      rw [target, add_sub_cancel_left, Pi.norm_single, norm_one]
    exact ⟨step _ _ (edge he ho) hd, step _ _ (edge he ho).symm ((norm_sub_rev _ _).trans hd)⟩
  exact hy.not_ge (((along (P := P) hxy stay).mp ⟨rfl, hx⟩).2)

theorem signed_along (hs : ∀ i e, ω.2 i e = true →
      0 < (ω.1 e.1).val i * (ω.1 (target e)).val i)
    (h : labels D ω k.1 x = labels D ω k.1 y) :
    signed k x ω.1 ↔ signed k y ω.1 := by
  refine along (P := fun z => signed k z ω.1) h fun e _ he => ?_
  rcases mul_pos_iff.mp (hs k.1 e he) with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · unfold signed
    split
    · exact iff_of_true hu hv
    · exact iff_of_false hu.not_gt hv.not_gt
  · unfold signed
    split
    · exact iff_of_false hu.not_gt hv.not_gt
    · exact iff_of_true hu hv

theorem active_of_cross (hs : ∀ i e, ω.2 i e = true →
      0 < (ω.1 e.1).val i * (ω.1 (target e)).val i)
    (ha : sites t n ⊆ A) (ht : 1 ≤ t * n) (hx : ‖x‖ ≤ t * n) (hy : t * n < ‖y‖)
    (ho : x ∉ A ∨ y ∉ A) (hk : signed k x ω.1)
    (hxy : labels D ω k.1 x = labels D ω k.1 y) :
    ∃ z ∈ (record A t n ω).active k, labels D ω k.1 z = labels D ω k.1 x := by
  obtain ⟨z, hz, he⟩ := visit ht hx hy hxy
  refine ⟨z, ⟨hz, (signed_along hs he).mpr hk, ?_⟩, he⟩
  rcases ho with h | h
  · exact exit (ha hz) h he
  · exact exit (ha hz) h (he.trans hxy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Bond
end
