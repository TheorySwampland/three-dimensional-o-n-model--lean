module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.VolumeMean

/-! The mean number of sites whose axis window loses half of its mass after the
complete bridge. Each such site pays its window, which carries one axial unit at
the pad scale; against the volume of the panel this is the drop of the axial
value from the pad scale to the record scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Relative
open Budget (dyadicLog IsRecord)
open Relative.Probe (frame lifted_points)
open Bridge.Prediction (observedSites mem_observedSites)
open Critical (slidingConstant slidingConstant_pos)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial axial_pos axial_lower betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

open scoped Classical in
/-- The mean number of sites with a bad axis window, for every start. -/
theorem axis_mean (hν : IsFreeBoundaryState betaChi ν) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ {Λ : Finset Site} {q : ↥Λ → ℝ} {o : Site} {v j : ℕ} {D : Finset ↥Λ}, (0:Site) ∈ Λ → 0 ≤ q →
      q ≤ 1 → frame o v ⊆ Λ → Pristine ν q (observedSites Λ (frame o v)) → 3 ≤ v →
      IsRecord (dyadicLog (boxSum ν)) (5/6) v → j ≤ v → D ⊆ observedSites Λ (frame o v) →
      (∀ x ∈ D, x.val + axisStep j ∈ frame o v ∧ x.val - axisStep j ∈ frame o v) → ∀ a : ↥Λ,
        ∑ b ∈ observedSites Λ (frame o v), ∫ t, ((D.filter fun x =>
          x ∈ bad (freeGraph betaChi_pos.le Λ) (axisWindow Λ j) q (t 0)).card:ℝ)
            ∂Marked.law (freeGraph betaChi_pos.le Λ) q a b ≤
          C * ((2:ℝ)^j/2^v)^c * ((2:ℝ)^v)^3 *
            ∑ x ∈ observedSites Λ (frame o v), response (freeGraph betaChi_pos.le Λ) q a x := by
  obtain ⟨c,hc,hp⟩ := axial_power hν
  obtain ⟨d,hd,hl⟩ := axial_lower hν
  have hs := slidingConstant_pos
  refine ⟨c,8*(slidingConstant*32^2)/d,hc,by positivity,?_⟩
  intro Λ q o v j D h0 hq hu hf hpr hv hrec hj hD hin a
  let S := observedSites Λ (frame o v)
  have hS {z : ↥Λ} : z ∈ S ↔ z.val ∈ frame o v := mem_observedSites ..
  have hpts : points S = frame o v := lifted_points hf
  have hr : 0 < axial ν (2^j) := axial_pos hν _
  have hwin (x : ↥Λ) (hx : x ∈ D) : axisWindow Λ j x ⊆ S := fun z hz => by
    simp only [axisWindow,Finset.mem_filter,Finset.mem_univ,true_and] at hz
    rcases hz with h | h
    · exact hS.mpr (h ▸ (hin x hx).1)
    · exact hS.mpr (h ▸ (hin x hx).2)
  have hsum := bad_sum (freeGraph betaChi_pos.le Λ) (q := q) (D := D) (D' := S) (Q := axisWindow Λ j)
    (R := axial ν (2^j)) (K := 2)
    (T := slidingConstant * 32^2 * boxSum ν (2^v)) (τ := fun b => if b ∈ S then 1 else 0) hq hr
    (fun x hx => axis_around hν h0 hpr (hD hx) (by rw [hpts]; exact (hin x hx).1)
      (by rw [hpts]; exact (hin x hx).2)) hD hwin
    (fun x z hz => axisWindow_symm j x z hz) (fun x _ => axisWindow_card j x h0)
    (fun b => by dsimp only; split_ifs <;> norm_num)
    (fun z hz => by
      simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter]
      refine le_trans (le_of_eq ?_) (Relative.Probe.frame_row hν hu (hS.mp hz))
      exact Finset.sum_congr rfl fun b _ => response_comm _ _ _ _) a
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_mem,Finset.univ_inter] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun x _ => response_nonneg ..))
  have h₁ := hl v hv hrec
  have h₂ := hp (2^j) (2^v) (by positivity) (Nat.pow_le_pow_right (by norm_num) hj)
  have hV : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have h₃ : boxSum ν (2^v) ≤ ((2:ℝ)^v)^3/d * (2 * ((2:ℝ)^j/2^v)^c * axial ν (2^j)) := by
    have he : (((2^j:ℕ):ℝ)/((2^v:ℕ):ℝ))^c = ((2:ℝ)^j/2^v)^c := by push_cast; rfl
    rw [he] at h₂
    have h₄ := h₁.trans h₂
    rw [mul_comm 3 v,pow_mul,mul_div_assoc',div_le_iff₀ hV] at h₄
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [h₄]
  have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 4*(slidingConstant*32^2)/axial ν (2^j))
  refine le_of_eq_of_le ?_ (h₅.trans_eq ?_)
  · field_simp
    ring
  · field_simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
