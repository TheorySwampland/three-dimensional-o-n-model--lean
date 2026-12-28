module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Free

/-! At the enlarged cube the ordinary endpoint product is on the
original graph. The distance to each of its two endpoints is a fixed
fraction of the outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival

open Critical NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian (betaChi)

variable {β D c K P : ℝ} {N i j s t : ℕ} {z : Site} {a b : ↥(box N)}

private theorem distant (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hd : Density D c) (hc : 0 < c) (hp : 0 < P)
    (hm : (2 : ℝ)^j * m β ≤ D) (hs : 1 ≤ s) (hs' : s ≤ 2^j) (hP : (2 : ℝ)^j ≤ P * s) :
    axial (XY.freeState β) s ≤ pointDecayConstant * P^3 / c * g β j := by
  have hx : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hβ := in_band hb
  have hC := pointDecayConstant_pos
  have hz := positive hβ (2^j)
  have hden := hd β hb (2^j) (one_le_pow₀ one_le_two)
    (by simpa only [Nat.cast_pow,Nat.cast_two] using hm)
  refine (Record.Axis.regular_upper (free_regular hβ) hs).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hden (by positivity))
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne',mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  change X β s / (s : ℝ)^3 ≤ P^3 * (X β (2^j) / ((↑(2^j : ℕ) : ℝ)^3))
  rw [Nat.cast_pow,Nat.cast_two,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (mono hβ hs') (pow_le_pow_left₀ (by positivity) hP 3)
    (by positivity) hz.le).trans_eq (by ring)

theorem product_le (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hd : Density D c) (hc : 0 < c) (hp : 0 < P)
    (hm : (2 : ℝ)^j * m β ≤ D) (hs : 1 ≤ s) (hs' : s ≤ 2^j) (hP : (2 : ℝ)^j ≤ P * s)
    (hf : ∀ x ∈ box t, z+x ∈ box N)
    (ha : (s : ℝ) + t ≤ ‖a.val-z‖) (hb' : (s : ℝ) + t ≤ ‖b.val-z‖) :
    product (freeGraph (in_band hb).1.le (box N)) 1 a b (box t) (place N z) ≤
      (pointDecayConstant * P^3 / c)^2 * g β j ^ 2 := by
  let G := freeGraph (in_band hb).1.le (box N)
  let Y (u : ↥(box N)) := (∑ x ∈ box t, response G 1 u (place N z x)) / (box t).card
  have hv : 0 < ((box t).card : ℝ) := Nat.cast_pos.mpr
    (Finset.card_pos.mpr ⟨0,by simp [mem_box_norm]⟩)
  have he (u : ↥(box N)) (hu : (s : ℝ) + t ≤ ‖u.val - z‖) :
      Y u ≤ pointDecayConstant * P^3 / c * g β j := by
    apply (div_le_iff₀' hv).mpr
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun x hx => ?_
    refine (response_le (in_band hb).1.le le_rfl _ _).trans
      (((free_regular (in_band hb)).le_axis ?_).trans (distant hb hd hc hp hm hs hs' hP))
    rw [place_eq hf x hx,norm_sub_rev,← sub_sub]
    exact le_trans (le_sub_iff_add_le.mpr ((add_le_add le_rfl
      (mem_box_norm.mp hx)).trans hu)) (norm_sub_norm_le _ _)
  have hn (u : ↥(box N)) : 0 ≤ Y u :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) hv.le
  rw [product_eq,← mul_pow,sq]
  exact mul_le_mul (he a ha) (he b hb') (hn b) ((hn a).trans (he a ha))

theorem free_outer (hb : β ∈ Set.Icc (betaChi / 2) betaChi)
    (hd : Density D c) (hc : 0 < c) (hK : 0 ≤ K) (hp : 0 < P)
    (hm : (2 : ℝ)^j * m β ≤ D) (hs : 1 ≤ s) (hs' : s ≤ 2^j) (hP : (2 : ℝ)^j ≤ P * s)
    (hf : ∀ x ∈ box (3*t), z+x ∈ box N)
    (ha : (s : ℝ) + (↑(3*t : ℕ) : ℝ) ≤ ‖a.val-z‖)
    (hb' : (s : ℝ) + (↑(3*t : ℕ) : ℝ) ≤ ‖b.val-z‖)
    (h : (visit (freeGraph (in_band hb).1.le (box N)) 1 a b (cube z t)).toReal * g β i ≤
      K * product (freeGraph (in_band hb).1.le (box N)) 1 a b (box (3*t)) (place N z)) :
    hit (in_band hb).1.le N t z (a.val,b.val) * g β i ≤
      (K * (pointDecayConstant * P^3 / c)^2) * g β j ^ 2 := by
  rw [hit_eq,mul_assoc K]
  exact h.trans (mul_le_mul_of_nonneg_left (product_le hb hd hc hp hm hs hs' hP hf ha hb') hK)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival
