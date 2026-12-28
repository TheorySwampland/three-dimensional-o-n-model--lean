module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Positive

/-! The two returns are physical changes of scale of a single
realized law. The selected centre retains every fixed-gap lower
bound. No regular-variation or joint full-mesh limit is used. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Filter MeasureTheory
open FirstZero.Return (Tail shift_up shift_down)
open FirstZero.Orbit (Cycle)
open Reheat (profile)
open Infrared (zoom)
open IntegerCharge.Growth.Return (Visits Carries Reads)
open scoped Topology

variable {D c M : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2} {q : Cycle}

theorem Family.up (h : Family s F) (hc : 0 < c) (hd : Density D c)
    (he : middle ∈ q.main.val) (d : ℕ) :
    min c (c / ((2:ℝ)^d)^3) ≤ profile (F q.main) (2^d) ∧
    zoom (F q.main) (profile (F q.main)) (2^d) = normalized (F (q.up d)) := by
  refine h.shift hc hd (by positivity) (v := fun k => k+d) (shift_up d q.main) ?_
  have hm : ∀ᶠ k in (q.main.val : Filter ℕ), k ∈ middle := he
  filter_upwards [hm,(s.moves d).filter_mono q.main.property] with k hk hs
  obtain ⟨hb,hu,_⟩ := hs hk
  exact ⟨hb, by rw [hu,pow_add,mul_comm]⟩

theorem Family.down (h : Family s F) (hc : 0 < c) (hd : Density D c)
    (he : middle ∈ q.main.val) (d : ℕ) :
    min c (c / (((2:ℝ)^d)⁻¹)^3) ≤ profile (F q.main) ((2^d)⁻¹) ∧
    zoom (F q.main) (profile (F q.main)) ((2^d)⁻¹) = normalized (F (q.down d)) := by
  refine h.shift hc hd (by positivity) (v := fun k => k-d) (shift_down d q.main) ?_
  have hm : ∀ᶠ k in (q.main.val : Filter ℕ), k ∈ middle := he
  filter_upwards [hm,(s.moves d).filter_mono q.main.property] with k hk hs
  obtain ⟨_,_,hb,hu⟩ := hs hk
  exact ⟨hb, by rw [← hu, pow_add, mul_comm (2^(s.u (k-d)) : ℝ), inv_mul_cancel_left₀ (by positivity)]⟩

structure Returns (P : FieldLaw 2) (q : Cycle) : Prop where
  inner : HasFieldLimit (q.inward.val : Filter ℕ)
    (fun d => zoom P (profile P) ((2^d)⁻¹)) (normalized P)
  outer : HasFieldLimit (q.outward.val : Filter ℕ)
    (fun d => zoom P (profile P) (2^d)) (normalized P)
  small : ∀ d : ℕ, 0 < profile P ((2^d)⁻¹)
  large : ∀ d : ℕ, 0 < profile P (2^d)

theorem Family.returns (h : Family s F) (hc : 0 < c) (hd : Density D c)
    (he : Visits middle q) (hr : Carries F q) : Returns (F q.main) q := by
  have hd' := h.down hc hd (q := q) he.centre
  have hu' := h.up hc hd (q := q) he.centre
  refine ⟨?_,?_,fun d => (lt_min hc (by positivity)).trans_le (hd' d).1,
    fun d => (lt_min hc (by positivity)).trans_le (hu' d).1⟩
  · obtain ⟨W,ht,hw⟩ := hr.inward
    have hh := h.tendsto_normalized hc hd ht
    rw [hw] at hh
    simp_rw [fun d => (hd' d).2]
    exact hh
  · obtain ⟨W,ht,hw⟩ := hr.outward
    have hh := h.tendsto_normalized hc hd ht
    rw [hw] at hh
    simp_rw [fun d => (hu' d).2]
    exact hh

/-- Extra readings may be prescribed after fixing the family. -/
theorem Family.choose (h : Family s F) (hc : 0 < c) (hd : Density D c)
    {ι : Type} [Countable ι] (f : ι → Tail → ℝ)
    (hf : ∀ k, @Measurable Tail ℝ (borel Tail) _ (f k)) :
    ∃ q : Cycle, Visits middle q ∧ Carries F q ∧ Returns (F q.main) q ∧
      ∀ k, Reads q (f k) := by
  obtain ⟨q,he,hr,hf'⟩ := h.recurrent f hf
  exact ⟨q,he,hr,h.returns hc hd he hr,hf'⟩

theorem Family.exists_return (h : Family s F) (hc : 0 < c) (hd : Density D c) :
    ∃ q : Cycle, Returns (F q.main) q := by
  obtain ⟨q,_,_,hr,_⟩ := h.choose hc hd (fun _ : Unit => fun _ => 0)
    (fun _ => (show Continuous (fun _ : Tail => (0:ℝ)) from continuous_const).borel_measurable)
  exact ⟨q,hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
