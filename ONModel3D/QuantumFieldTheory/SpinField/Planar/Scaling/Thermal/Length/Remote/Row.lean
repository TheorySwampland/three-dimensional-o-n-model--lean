module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Lower

/-! Payment for lost rows in an ordinary path. No field or marked
endpoint must survive the last step of the path. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (place)
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response response_mono response_nonneg)
open Weak (level)
open Weak.Lower

variable {β : ℝ} {s B N : ℕ} {z x : Site} {q r : ↥(box N) → ℝ}

theorem row (hb : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (hc : 54 * slidingConstant * expense ≤ B) (hs : B ≤ s)
    (hq : Linear.Clear q z (4*s)) (hx : ‖x‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ)) :
    2 * (portion B * X β s) ≤
      ∑ y ∈ box (3*s), response (freeGraph hb.1.le (box N)) q (place N z x) (place N z y) := by
  let m := s/B
  have hp : 0 < B := by omega
  have hm : 1 ≤ m := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hs)
  have hms : m ≤ s := Nat.div_le_self _ _
  have h₀ : s ≤ 2*B*m := by
    have he := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self m)
    exact (he.le.trans (Nat.mul_le_mul_right B (show m+1 ≤ 2*m by omega))).trans_eq (by ring)
  have h₁ : 54 * slidingConstant * expense * m ≤ s :=
    (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) m)).trans
      (by exact_mod_cast Nat.mul_div_le s B)
  let e := 12 * Drop.axial (XY.freeState β) s + level β s ^ 2
  have hl : 2 * (portion B * X β s) ≤
      ∑ v ∈ box m, (spinTwoPoint (XY.freeState β) v - e) := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
    change _ ≤ X β m - _
    unfold e
    linarith only [lower hb hp hm hms h₀,paid hb hm hms h₁]
  refine hl.trans (Finset.sum_le_sum_of_injOn (fun v => x+v)
    (fun _ _ _ _ h => add_left_cancel h) ?_ (fun v hv => ?_) (fun _ _ _ => response_nonneg ..))
  · exact Finset.image_subset_iff.mpr fun _ hv => room hx hv
  · have hu := near hb hB id q hq x hx v hv
    apply sub_le_iff_le_add.mpr
    exact hu.trans (add_le_add le_rfl (le_add_of_nonneg_right (sq_nonneg _)))

theorem count (hb : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (hc : 54 * slidingConstant * expense ≤ B) (hs : B ≤ s) {D : Finset Site}
    (hx : ∀ x ∈ D, ‖x‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ))
    (hq : Linear.Clear q z (4*s)) (hr : r ≤ q) :
    let G := freeGraph hb.1.le (box N)
    ((bad G r (place N z) D s (portion B * X β s)).card:ℝ) * (portion B * X β s) ≤
      Weak.Loss.damage G q (box (3*s)) (place N z) r := by
  intro G
  have h₀ : bad G r (place N z) D s (portion B * X β s) ⊆ box (3*s) := by
    intro i hi
    rw [mem_box_norm]
    push_cast
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hx i (Finset.mem_filter.mp hi).1)
  rw [← nsmul_eq_mul,← Finset.sum_const,Weak.Loss.damage]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg h₀ (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (response_mono G hr _ _)))
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hi',ht⟩ := Finset.mem_filter.mp hi
  have hu := row hb hB hc hs hq (hx i hi')
  rw [Finset.sum_sub_distrib]
  unfold G at ht ⊢
  linarith only [hu,ht]

theorem bounds (hb : β ∈ Set.Ioc 0 betaChi) (hB : 6 ≤ B)
    (hc : 54 * slidingConstant * expense ≤ B) (hs : B ≤ s) {D : Finset Site} {t : ℕ}
    (ht : 1 ≤ t) (hts : t ≤ s) (hd : (t:ℝ)^3 ≤ D.card)
    (hx : ∀ x ∈ D, ‖x‖ + (↑(s/B : ℕ) : ℝ) ≤ 3*(s:ℝ))
    (hq : Linear.Clear q z (4*s)) (hr : r ≤ q) :
    let G := freeGraph hb.1.le (box N)
    let P := place N z
    Weak.Loss.damage G q (box (3*s)) P r ≤ cutoff (portion B) β s t * ((box (3*s)).card:ℝ)^2 →
      Weak.Loss.damage G q D P r / (D.card:ℝ)^2 ≤ level β s ^ 2 ∧
      2 * ((bad G r P D s (portion B * X β s)).card:ℝ) * (s:ℝ)^2 ≤ D.card * (t:ℝ)^2 := by
  intro G P hl
  have hp := portion_pos (show 1 ≤ B by omega)
  have h₀ : 0 < (D.card:ℝ) := (pow_pos (Nat.cast_pos.mpr ht) 3).trans_le hd
  refine ⟨?_,for_count hp hb (ht.trans hts) hts hd ((count hb hB hc hs hx hq hr).trans hl)⟩
  have hD : D ⊆ box (3*s) := by
    intro i hi
    rw [mem_box_norm]
    push_cast
    exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hx i hi)
  rw [div_le_iff₀ (sq_pos_of_pos h₀),mul_comm (level β s ^ 2)]
  refine le_trans ?_ (hl.trans (for_square hp (ht.trans hts) hd β))
  unfold Weak.Loss.damage
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (response_mono G hr _ _)))
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hD
    (fun _ _ _ => sub_nonneg.mpr (response_mono G hr _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
