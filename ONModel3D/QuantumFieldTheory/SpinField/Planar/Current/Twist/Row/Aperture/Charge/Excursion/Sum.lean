module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Definition

/-! Sum a pointwise two-mark bound over the normalized endpoint
window. The second mark is confined to a cube around the first. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open NonGaussian Qualification
open Threshold (axial axial_pos)
open Scaling.Record.Contact (Annulus unit unit_pos window region around around_mem around_card cube_upper)
open Chosen (Law)
open scoped ENNReal Classical

variable {ν : Law} {V : Annulus} {N i j : ℕ} {C H : ℝ} {x y : Site}

private theorem endpoint_sum (hν : IsFreeBoundaryState betaChi ν)
    (hp : ∀ e ∈ window j,
      (∑' v, ∑' w, ∑' r, entry V N j (2*2^i) H x y e v w r) ≤
        ENNReal.ofReal (C * axial ν (2^j) * amplitude ν (2^j)^2)) :
    (∑ e ∈ window j, ∑' v, ∑' w, ∑' r,
      ENNReal.ofReal (unit ν j) * entry V N j (2*2^i) H x y e v w r) ≤
      if y ∈ around x (2*2^i) then ENNReal.ofReal (C * amplitude ν (2^j)^2) else 0 := by
  split
  · simp only [ENNReal.tsum_mul_left,← Finset.mul_sum]
    refine (mul_le_mul_right (Finset.sum_le_card_nsmul _ _ _ hp) _).trans_eq ?_
    rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (unit_pos hν _).le]
    have ha := axial_pos hν (2^j)
    have hc : 0 < ((window j).card : ℝ) :=
      pos_of_mul_pos_left (inv_pos.mp (unit_pos hν j)) ha.le
    congr 1
    rw [unit]
    field_simp
  · rename_i hy
    have hd : ¬ dist x y ≤ 2 * (2:ℝ)^i := by
      simpa only [around_mem,dist_eq_norm,norm_sub_rev x y,Nat.cast_mul,Nat.cast_two,Nat.cast_pow]
        using hy
    have he (e : Site × Site) (v w r : List ↥(box N)) :
        entry V N j (2*2^i) H x y e v w r = 0 := by
      unfold entry
      split <;> simp [Good,hd]
    simp [he]

private theorem inner_sum (hν : IsFreeBoundaryState betaChi ν)
    (hp : ∀ y ∈ region V j, ∀ e ∈ window j,
      (∑' v, ∑' w, ∑' r, entry V N j (2*2^i) H x y e v w r) ≤
        ENNReal.ofReal (C * axial ν (2^j) * amplitude ν (2^j)^2)) :
    (∑ y ∈ region V j, ∑ e ∈ window j, ∑' v, ∑' w, ∑' r,
      ENNReal.ofReal (unit ν j) * entry V N j (2*2^i) H x y e v w r) ≤
      ↑(box (2*2^i)).card * ENNReal.ofReal (C * amplitude ν (2^j)^2) := by
  refine (Finset.sum_le_sum fun y hy => endpoint_sum hν (hp y hy)).trans ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_left
  have hs : (region V j).filter (fun y => y ∈ around x (2*2^i)) ⊆ around x (2*2^i) :=
    fun _ h => (Finset.mem_filter.mp h).2
  exact Nat.cast_le.mpr ((Finset.card_le_card hs).trans_eq (around_card ..))

@[expose] noncomputable def pairFactor (V : Annulus) : ℝ :=
  (2*↑(V.C+2:ℕ)+1:ℝ)^3 * 125

theorem pairFactor_pos (V : Annulus) : 0 < pairFactor V := by unfold pairFactor; positivity

theorem sum_point (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C)
    (hp : ∀ x ∈ region V j, ∀ y ∈ region V j, ∀ e ∈ window j,
      (∑' v, ∑' w, ∑' r, entry V N j (2*2^i) H x y e v w r) ≤
        ENNReal.ofReal (C * axial ν (2^j) * amplitude ν (2^j)^2)) :
    mass ν V N j (2*2^i) H ≤ ENNReal.ofReal
      (pairFactor V * C * ((2:ℝ)^j)^3 * ((2:ℝ)^i)^3 * amplitude ν (2^j)^2) := by
  refine (Finset.sum_le_card_nsmul _ _ _ (fun x hx => inner_sum hν (hp x hx))).trans ?_
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := cube_upper (V.C+2) (t := 2^j) (one_le_pow₀ one_le_two)
  have h₂ := cube_upper 2 (t := 2^i) (one_le_pow₀ one_le_two)
  rw [Nat.cast_pow,Nat.cast_two] at h₁
  norm_num at h₂
  refine (mul_le_mul h₁ (mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ C * amplitude ν (2^j)^2)) (by positivity) (by positivity)).trans_eq ?_
  unfold pairFactor
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
