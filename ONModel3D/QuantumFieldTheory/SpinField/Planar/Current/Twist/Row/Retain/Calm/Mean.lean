module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Coordinate

/-! Mean counts of sites with bad rings and bad axial neighbours.
The upper comparison for an arrival graph costs a factor of two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Chain Relative
open Adaptive (axisStep axial_power bad bad_sum)
open Relative.Probe (frame)
open Bridge.Prediction (region mem_region)
open Critical (mem_box_norm slidingConstant slidingConstant_pos)
open Threshold (axial axial_pos)
open Arrival

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M : ℕ}

open scoped Classical in
/-- The mean number of sites with a bad axis window, for every start. -/
theorem axis_mean (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) {E : ℝ} (hE : 0 < E) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {S : Arrival} {v j : ℕ} {D : Finset S.I}, Indexed S →
      S.Ready M v → S.Bounds ν v →
      boxSum ν (2^v) ≤ E * (((2:ℝ)^v)^3 * axial ν (2^v)) → j ≤ v → D ⊆ S.panel v →
      (∀ x ∈ D, (S.loc x) + axisStep j ∈ frame S.o v ∧ (S.loc x) - axisStep j ∈ frame S.o v) → ∀ a : S.I,
        ∑ b ∈ S.panel v, ∫ t, ((D.filter fun x =>
          x ∈ bad S.graph (axisWindow S j) S.q (t 0)).card:ℝ)
            ∂Marked.law S.graph S.q a b ≤
          C * ((2:ℝ)^j/2^v)^c * ((2:ℝ)^v)^3 *
            ∑ x ∈ S.panel v, response S.graph S.q a x := by
  obtain ⟨c,hc,hp⟩ := axial_power hν
  have hs := slidingConstant_pos
  refine ⟨c,8*(2*(slidingConstant*32^2))*E,hc,by positivity,?_⟩
  intro S v j D h0 h hpr hbox hj hD hin a
  have hf := frame_domain hM h
  have hq := h.nonneg
  have hr : 0 < axial ν (2^j) := axial_pos hν _
  have hwin (x : S.I) (hx : x ∈ D) : axisWindow S j x ⊆ S.panel v := fun z hz => by
    simp only [axisWindow,Finset.mem_filter,Finset.mem_univ,true_and] at hz
    rcases hz with h | h
    · exact mem_panel.mpr (h ▸ (hin x hx).1)
    · exact mem_panel.mpr (h ▸ (hin x hx).2)
  have hsum := bad_sum S.graph (q := S.q) (D := D) (D' := S.panel v) (Q := axisWindow S j)
    (R := axial ν (2^j)) (K := 2)
    (T := 2*(slidingConstant*32^2) * boxSum ν (2^v)) (τ := fun b => if b ∈ S.panel v then 1 else 0) hq hr
    (fun x hx => axis_around hν h0 hpr (hD hx) (hin x hx).1 (hin x hx).2 hf) hD hwin
    (fun x z hz => axis_symm j x z hz) (fun x _ => axis_card h0 j x)
    (fun b => by dsimp only; split_ifs <;> norm_num)
    (fun z hz => by
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
      exact frame_row hν hM h hpr z hz) a
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => response_nonneg ..))
  have h₂ := hp (2^j) (2^v) (by positivity) (Nat.pow_le_pow_right (by norm_num) hj)
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have h₃ : boxSum ν (2^v) ≤ E * (((2:ℝ)^v)^3 * (2 * ((2:ℝ)^j/2^v)^c * axial ν (2^j))) := by
    have he : (((2^j:ℕ):ℝ)/((2^v:ℕ):ℝ))^c = ((2:ℝ)^j/2^v)^c := by push_cast; rfl
    rw [he] at h₂
    exact hbox.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hV.le) hE.le)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*(2*(slidingConstant*32^2))/axial ν (2^j))
  refine le_of_eq_of_le ?_ (h₅.trans_eq ?_)
  · field_simp
    ring
  · field_simp
    ring

open scoped Classical in
/-- The mean number of sites with a bad ring, for every start. -/
theorem ring_mean (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M) {E : ℝ} (hE : 0 < E) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {S : Arrival} {v i : ℕ} {D : Finset S.I}, Indexed S →
      S.Ready M v → S.Bounds ν v →
      boxSum ν (2^v) ≤ E * (((2:ℝ)^v)^3 * axial ν (2^v)) → 12*2^i ≤ 2^v →
      D ⊆ S.panel v → (∀ x ∈ D, region (S.loc x) (2*2^i) ⊆ frame S.o v) → ∀ a : S.I,
        ∑ b ∈ S.panel v, ∫ t, ((D.filter fun x =>
          x ∈ bad S.graph (ring S i) S.q (t 0)).card:ℝ)
            ∂Marked.law S.graph S.q a b ≤
          C * ((2:ℝ)^i/2^v)^c * ((2:ℝ)^v)^3 *
            ∑ x ∈ S.panel v, response S.graph S.q a x := by
  obtain ⟨c,hc,hp⟩ := axial_power hν
  have hs := slidingConstant_pos
  refine ⟨c,2048*(2*(slidingConstant*32^2))*E*(2*12^c),hc,by positivity,?_⟩
  intro S v i D h0 h hpr hbox hi hD hin a
  have hf := frame_domain hM h
  have hq := h.nonneg
  have hr : 0 < axial ν (12*2^i) := axial_pos hν _
  have hring (x : S.I) (hx : x ∈ D) : ring S i x ⊆ S.panel v := fun z hz => mem_panel.mpr (hin x hx
    (mem_region.mpr (mem_box_norm.mpr ((mem_ring.mp hz).2.trans_eq (by push_cast; ring)))))
  have hsum := bad_sum S.graph (q := S.q) (D := D) (D' := S.panel v) (Q := ring S i)
    (R := ((2:ℝ)^i)^3 * axial ν (12*2^i) / 2) (K := 512*((2:ℝ)^i)^3)
    (T := 2*(slidingConstant*32^2) * boxSum ν (2^v)) (τ := fun b => if b ∈ S.panel v then 1 else 0) hq (by positivity)
    (fun x hx => ring_mass hν h0 hpr (hD hx) (hring x hx) ((hin x hx).trans hf)) hD hring
    (fun _ _ => ring_comm.mp) (fun x _ => ring_upper h0 i x) (fun b => by dsimp only; split_ifs <;> norm_num)
    (fun z hz => by
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
      exact frame_row hν hM h hpr z hz) a
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => response_nonneg ..))
  have h₂ := hp (12*2^i) (2^v) (by positivity) hi
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have h₃ : boxSum ν (2^v) ≤ E * (((2:ℝ)^v)^3 * (2 * (12^c * ((2:ℝ)^i/2^v)^c) * axial ν (12*2^i))) := by
    have he : (((12*2^i:ℕ):ℝ)/((2^v:ℕ):ℝ))^c = 12^c * ((2:ℝ)^i/2^v)^c := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      congr 1
      push_cast
      ring
    rw [he] at h₂
    exact hbox.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ hV.le) hE.le)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2048*(2*(slidingConstant*32^2))/axial ν (12*2^i))
  refine le_of_eq_of_le ?_ (h₅.trans_eq ?_)
  · field_simp
    ring
  · field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
