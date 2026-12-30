module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Group
import Mathlib.Tactic.Ring

/-! Private randomization in both directions preserves every
averaged score. The equivalence is retained by grouping tiles and by
joining independent reports on the same spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Sensor (rows likelihood_part integral_draw)
open Recovery.Layer.Band.Tree (grouped child)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {c : Site} {L n : ℕ}

def Same (P : Sensor A c L) (Q : Sensor B c L) : Prop :=
  ∀ i, Matching (fun σ => P.read σ i) (fun σ => Q.read σ i)

namespace Same

variable {P : Sensor A c L} {Q : Sensor B c L} {R : Sensor C c L} {T : Sensor D c L}

theorem refl (P : Sensor A c L) : Same P P := fun _ => Matching.refl _

theorem symm (h : Same P Q) : Same Q P := fun i => (h i).symm

theorem trans (h : Same P Q) (h' : Same Q R) : Same P R := fun i => (h i).trans (h' i)

theorem pair (h : Same P Q) (h' : Same R T) : Same (P.pair R) (Q.pair T) :=
  fun i => (h i).pair (h' i)

theorem group (h : Same P Q) (g : ℕ) : Same (grouped P g) (grouped Q g) :=
  fun i => Matching.array (I := ↥(box g))
    (P := fun d σ => P.read σ (child g i d)) (Q := fun d σ => Q.read σ (child g i d))
    fun d => h (child g i d)

private theorem error (v : Site) (x : Word A n) (y : Word B n)
    (h : ∀ i, ∃ a > (0:ℝ), ∀ σ, (P.read σ i.val).mass (x i) = a * (Q.read σ i.val).mass (y i)) :
    P.localError v x = Q.localError v y := by
  choose a ha he using h
  refine Recovery.Letter.Channel.mark_eq c L v _ _ 0 0
    (Finset.prod_pos (s := rows n v) fun i _ => ha i) ?_
  intro σ
  rw [likelihood_part,likelihood_part]
  simp only [he,Finset.prod_mul_distrib]

variable [MeasurableSpace A] [MeasurableSpace B] [MeasurableSingletonClass A]
    [MeasurableSingletonClass B]

set_option maxHeartbeats 400000 in
theorem average (h : Same P Q) (n : ℕ) (v : Site) : P.average n v = Q.average n v := by
  funext σ
  unfold Same Matching at h
  choose t u ht hu hs hr he using h
  let M (x : Word A n) (y : Word B n) := ∏ i, t i.val (x i) (y i)
  let N (y : Word B n) (x : Word A n) := ∏ i, u i.val (y i) (x i)
  have hm (x : Word A n) : ∑ y, M x y = 1 :=
    Matching.product_total (I := ↥(box n)) (fun i => t i.val (x i)) fun i => hs i.val (x i)
  have hn (y : Word B n) : ∑ x, N y x = 1 :=
    Matching.product_total (I := ↥(box n)) (fun i => u i.val (y i)) fun i => hr i.val (y i)
  have hw (x : Word A n) (y : Word B n) : P.weight x σ * M x y = Q.weight y σ * N y x := by
    change (∏ i, (P.read σ i.val).mass (x i)) * (∏ i, t i.val (x i) (y i)) =
      (∏ i, (Q.read σ i.val).mass (y i)) * (∏ i, u i.val (y i) (x i))
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => he i.val σ _ _
  have ha (x : Word A n) (y : Word B n) (hM : M x y ≠ 0) :
      P.localError v x = Q.localError v y := by
    refine error v x y fun i => ?_
    have hp := lt_of_le_of_ne (ht i.val (x i) (y i))
      (Ne.symm (Finset.prod_ne_zero_iff.mp hM i (Finset.mem_univ _)))
    have hq : 0 < u i.val (y i) (x i) :=
      pos_of_mul_pos_right ((mul_pos ((P.read σ i.val).positive (x i)) hp).trans_eq
        (he i.val σ (x i) (y i))) ((Q.read σ i.val).positive (y i)).le
    refine ⟨_,div_pos hq hp,fun τ => ?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff hp.ne',mul_comm (u _ _ _)]
    exact he i.val τ (x i) (y i)
  unfold Sensor.average
  rw [integral_draw,integral_draw]
  calc
    _ = ∑ x, ∑ y, P.weight x σ * M x y * P.localError v x σ := by
      simp_rw [← Finset.sum_mul,← Finset.mul_sum,hm,mul_one]
    _ = ∑ x, ∑ y, Q.weight y σ * N y x * Q.localError v y σ := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hM : M x y = 0
      · rw [← hw,hM,mul_zero,zero_mul,zero_mul]
      · rw [hw,ha x y hM]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul,← Finset.mul_sum,hn,mul_one]

theorem everywhere (h : Same P Q) {δ : ℝ} (hP : Everywhere P δ) : Everywhere Q δ := by
  intro n hn v hv
  rw [← h.average]
  exact hP n hn v hv

end Same

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
