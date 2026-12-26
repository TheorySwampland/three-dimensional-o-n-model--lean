module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Ratio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Adding a second vertex changes the ratio by at most `2 / r`. In particular the two
normalized insertions factor up to an additive constant, nullcone/diagram.md (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset

variable {ι : Type} [LinearOrder ι] {V S : Finset ι} {u v : ι}
  {W : ι → ι → ℝ} {H : ι → ℝ} {r K : ℝ}

theorem change_fraction {a b w : ℝ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hd : |a - b| ≤ 2 / r) :
    |w / a - w / b| ≤ (2 / r) / r ^ 2 := by
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  rw [show w / a - w / b = w * (b - a) / (a * b) by field_simp,
    abs_div, abs_mul, abs_of_nonneg hw, abs_sub_comm, abs_of_pos (mul_pos ha' hb')]
  refine div_le_div₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _) hw').trans hd)
    (by positivity) ?_
  rw [sq]
  exact mul_le_mul ha hb hr.le ha'.le

namespace Range

variable (h : Range W H V r K)
include h

theorem change (hS : S ⊆ V) (hu : u ∈ V) (hv : v ∈ V) (hu' : u ∉ S) (hv' : v ∉ S)
    (hne : u ≠ v) : |ratio W H (insert v S) u - ratio W H S u| ≤ 2 / r := by
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    have hr := h.pos
    have hs : insert v S ⊆ V := insert_subset hv hS
    let t (a : ι) := W u a / ratio W H (S.erase a) a
    let t' (a : ι) := W u a / ratio W H ((insert v S).erase a) a
    have hd (a : ι) (ha : a ∈ S) : |t' a - t a| ≤ (2 / r) / r ^ 2 := by
      have hna : v ≠ a := fun e => hv' (e ▸ ha)
      have ha' : a ∉ insert v (S.erase a) := by simp [hna.symm]
      have hA := (erase_subset a S).trans hS
      unfold t' t
      rw [erase_insert_of_ne hna]
      exact change_fraction hr (h.cost (insert_subset hv hA) (hS ha) ha').1
        (h.cost hA (hS ha) (notMem_erase _ _)).1
        (h.edge u hu a (hS ha)).1 (h.edge u hu a (hS ha)).2
        (ih _ (erase_ssubset ha) hA (hS ha) (notMem_erase _ _)
          (fun hm => hv' (mem_of_mem_erase hm)) hna.symm)
    have h1 : |∑ a ∈ S, (t' a - t a)| ≤ 1 / r := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hd).trans ?_)
      rw [nsmul_eq_mul, mul_div_assoc', le_div_iff₀' (by positivity : 0 < r)]
      field_simp
      nlinarith [h.card hS]
    have h2 : |W u v / ratio W H S v| ≤ 1 / r := by
      have h3 := (h.cost hS hv hv').1
      obtain ⟨hw, hw'⟩ := h.edge u hu v hv
      rw [abs_of_nonneg (div_nonneg hw (hr.le.trans h3))]
      exact div_le_div₀ zero_le_one hw' hr h3
    rw [ratio_step h.symm (by simp [hne, hu']) (h.positive hs),
      ratio_step h.symm hu' (h.positive hS), sum_insert hv', erase_insert hv']
    change |H u - (W u v / ratio W H S v + ∑ a ∈ S, t' a) - (H u - ∑ a ∈ S, t a)| ≤ _
    rw [sum_sub_distrib] at h1
    rw [abs_le] at h1 h2 ⊢
    rw [show 2 / r = 1 / r + 1 / r by ring]
    constructor <;> linarith

theorem twice (hS : S ⊆ V) (hu : u ∈ V) (hv : v ∈ V) (hu' : u ∉ S) (hv' : v ∉ S)
    (hne : u ≠ v) :
    |matching W H (insert u (insert v S)) / matching W H S -
      ratio W H S u * ratio W H S v| ≤ 2 * K := by
  have hr := h.pos
  obtain ⟨h1, h2⟩ := h.cost hS hv hv'
  rw [h.extend (insert_subset hv hS) u, h.extend hS v, ← mul_assoc,
    mul_div_cancel_right₀ _ (h.positive hS).ne', ← sub_mul, abs_mul,
    abs_of_pos (hr.trans_le h1)]
  exact (mul_le_mul (h.change hS hu hv hu' hv' hne) h2 (hr.le.trans h1)
    (by positivity)).trans_eq (by field_simp)

theorem erase (hS : S ⊆ V) (hu : u ∈ S) :
    r * matching W H (S.erase u) ≤ matching W H S := by
  have hs := (erase_subset u S).trans hS
  have h1 := (h.cost hs (hS hu) (notMem_erase u S)).1
  rwa [ratio, insert_erase hu, le_div_iff₀ (h.positive hs)] at h1

theorem remove_two (hS : S ⊆ V) (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    |matching W H ((S.erase u).erase v) / matching W H S| ≤ 1 / r ^ 2 := by
  have hs := (erase_subset u S).trans hS
  have hp := h.positive ((erase_subset v _).trans hs)
  have hr := h.pos
  rw [abs_of_pos (div_pos hp (h.positive hS)), div_le_div_iff₀ (h.positive hS) (by positivity),
    one_mul, sq, mul_comm, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.erase hs (mem_erase.mpr ⟨hne.symm, hv⟩))
    hr.le).trans (h.erase hS hu)

end Range

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
