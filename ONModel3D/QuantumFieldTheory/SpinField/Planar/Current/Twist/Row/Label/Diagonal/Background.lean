module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Partner

/-! Two visits in different charge backgrounds. The first moves
a separated ordinary partner to a designated site. The second folds
the two negative labels together, leaving the other exterior endpoint
unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram XY
open Scaling.Thermal.Length.Arrival (four four_nonneg)

def moveCost (K : ℝ) := 4 * price K ^ 2 * K * loss K ^ 2
def foldCost (K : ℝ) := 4 * slope K * K * moveCost K

variable {K g b n : ℝ}

theorem moveCost_pos (hk : 1 ≤ K) : 0 < moveCost K := by
  have hp := zero_lt_one.trans_le hk
  have hr := price_pos hk
  have hl := loss_pos hk
  unfold moveCost
  positivity

theorem foldCost_pos (hk : 1 ≤ K) : 0 < foldCost K := by
  have hp := zero_lt_one.trans_le hk
  have hr := slope_pos hk
  have hl := moveCost_pos hk
  unfold foldCost
  positivity

private theorem move_arith {A H : ℝ} (hk : 1 ≤ K) (hg : 0 < g)
    (hn : 0 < n) (hb : 0 < b) (ha : 0 < A)
    {α : Type} (S : Finset α) (t : α → ℝ) (hs : n ≤ loss K * S.card)
    (hl : ∀ a ∈ S, b * A ≤ loss K * t a)
    (hu : g / price K * (∑ a ∈ S, t a) ≤ 4 * (price K * (K * n * g)) * H) :
    b * A ≤ moveCost K * H := by
  have hw := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hw
  have ht := (mul_le_mul_of_nonneg_right hs (mul_pos hb ha).le)
  rw [mul_assoc (loss K)] at ht
  have hj := ht.trans (mul_le_mul_of_nonneg_left hw (loss_pos hk).le)
  rw [div_mul_eq_mul_div, div_le_iff₀ (price_pos hk)] at hu
  apply le_of_mul_le_mul_left _ (mul_pos hn hg)
  unfold moveCost
  linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (loss K)),
    mul_le_mul_of_nonneg_left hj hg.le]

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {G : Graph I E} {q : I → ℝ} {D B V F : Finset α} {P : α → I}
    {i j : α} {y : I} (h : Local G q D P B K g b)

namespace Local
include h

theorem move (hi : i ∈ D) (s : Spread G q D P B K g b i V)
    (hy : 0 < response G q y (P i)) (hj : j ∈ V)
    (hw : response G q y (P j) ≤ cap K * response G q y (P i)) :
    b * response G q y (P i) ≤ moveCost K * four G y (P j) (P i) (P i) q := by
  obtain ⟨v,S,a⟩ := h.anchor hi s hy hj
  have hS := a.inside.trans s.inside
  have hI := h.full i (h.inside hi)
  have hV := h.full v (s.inside a.mem)
  have hu := pos_of_mul_pos_right ((mul_pos h.double hy).trans_le a.good) (loss_pos h.one).le
  let p := source y (P v) (P i)
  have hp := source_pos hI hV hu
  have hupp (u) (hu' : u ∈ S) (z) (hz : z ∈ V)
      (hzv : response G q (P z) (P v) ≤ cap K * g)
      (hyz : response G q y (P z) ≤ cap K * response G q y (P i)) :
      kernel G q p (P u) (P z) ≤ price K * response G q (P z) (P u) :=
    source_upper h.one h.positive hI hV (h.full u (hS hu')) (h.full z (s.inside hz))
      hu a.good (h.lower v (s.inside a.mem) i (h.inside hi)) (s.leg v a.mem)
      (s.leg u (a.inside hu')) (h.lower z (s.inside hz) u (hS hu')) hzv hyz
      (s.upper v a.mem u (a.inside hu'))
  have hr := price_pos h.one
  have hM := mul_nonneg hr.le (mul_nonneg (mul_nonneg h.pos.le h.card_pos.le) h.positive.le)
  refine move_arith h.one h.positive h.card_pos h.double hy S
    (fun u => four G y (P u) (P i) (P i) q) a.size a.spread ?_
  refine transport G q p hp S P (h.injective.mono hS) (P j) (P v)
    (div_pos h.positive hr) hM hu.le ?_ ?_ (fun u => four G y u (P i) (P i) q)
    (source_end hI hV hu (h.full j (s.inside hj)))
    (fun u hu' => source_end hI hV hu (h.full u (hS hu')))
  · intro u hu'
    exact kernel_lower hp h.one h.positive (h.full u (hS hu')) (h.full j (s.inside hj))
      (h.lower j (s.inside hj) u (hS hu')) (hupp u hu' j hj a.target hw)
  · intro z hz
    refine (Finset.sum_le_sum fun u hu' => hupp u hu' z (a.inside hz)
      (a.pair z hz) (a.weak z hz)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.sum (hS hz) hS) hr.le

theorem fold (hi : i ∈ D) (s : Spread G q D P B K g b i V)
    (hy : 0 < response G q y (P i)) (hf : F ⊆ V)
    (hw : ∀ j ∈ F, response G q y (P j) ≤ cap K * response G q y (P i)) (x : I) :
    (∑ j ∈ F, four G x y (P i) (P j) q) * b ≤
      foldCost K * (D.card:ℝ) * g * four G x y (P i) (P i) q := by
  have hF := hf.trans s.inside
  have hI := h.full i (h.inside hi)
  let p := evaluation (P i) / evaluation y
  have hr := moveCost_pos h.one
  have hs := slope_pos h.one
  have hM := mul_nonneg hs.le (mul_nonneg (mul_nonneg h.pos.le h.card_pos.le) h.positive.le)
  have hlo (a) (ha : a ∈ F) : b / moveCost K ≤ kernel G q p (P i) (P a) := by
    rw [div_le_iff₀ hr]
    apply le_of_mul_le_mul_left _ hy
    unfold p
    rw [← mul_assoc, reverse_four hI hy hI (h.full a (hF ha)), mul_comm _ (moveCost K),
      mul_comm (response ..)]
    have he : four G (P a) y (P i) (P i) q = four G y (P a) (P i) (P i) q := by
      unfold four
      rw [add_comm (Pi.single y _)]
    rw [he]
    exact h.move hi s hy (hf ha) (hw a ha)
  have hhi (z) (hz : z ∈ F) :
      (∑ a ∈ F, kernel G q p (P a) (P z)) ≤ slope K * (K * (D.card:ℝ) * g) := by
    refine (Finset.sum_le_sum fun a ha =>
      reverse_upper h.one h.positive hI (h.full a (hF ha)) (h.full z (hF hz))
        hy (h.lower z (hF hz) a (hF ha)) (s.leg z (hf hz)) (hw a ha)).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.sum (hF hz) hF) hs.le
  have ht := transport G q p (reverse_pos hI hy) F P (h.injective.mono hF) (P i) x
    (div_pos h.double hr) hM (mul_nonneg (Real.sqrt_nonneg (q x)) hy.le)
    hlo hhi (fun u => four G x y (P i) u q) (reverse_end hI hy hI x)
    (fun a ha => reverse_end hI hy (h.full a (hF ha)) x)
  rw [div_mul_eq_mul_div, div_le_iff₀ hr] at ht
  exact (mul_comm ..).trans_le (ht.trans_eq (by unfold foldCost; ring))

end Local

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
