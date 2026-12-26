module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample.Support.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Upper
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Cost

/-! The two support diameters enlarge the inner scales by the same
fixed number of dyadic steps. After paying for these shifts the four
tests enter only through their total weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample

open NonGaussian Scaling Scaling.Collision Split

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ c C : ℝ}
  {i b : ℕ} {o : Site} {F : Weights}

private theorem diameter {x y : Site} (hx : x ∈ patch i b o) (hy : y ∈ patch i b o) :
    ‖x-y‖ ≤ (2:ℝ)^(i+(b+1)) := by
  rw [← add_assoc, pow_succ, mul_two]
  refine le_trans ?_ (add_le_add ((mem_patch ..).mp hx) ((mem_patch ..).mp hy))
  simpa only [sub_sub_sub_cancel_right] using norm_sub_le (x-o) (y-o)

private theorem mix_le (hf : Packet i b o c C F) {A : Site → Site → ℝ} {B : ℝ}
    (hC : 0 < C) (hB : 0 ≤ B) (ha : ∀ u ∈ patch i b o, ∀ v ∈ patch i b o, A u v ≤ B) :
    mix (patch i b o) F A ≤ C^2 * B := by
  calc
    _ ≤ ∑ u ∈ patch i b o, ∑ v ∈ patch i b o, F 0 u * F 1 v * B :=
      Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (ha u hu v hv) (mul_nonneg (hf.nonneg ..) (hf.nonneg ..))
    _ = (∑ u ∈ patch i b o, F 0 u) * (∑ v ∈ patch i b o, F 1 v) * B := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hf.upper 0) (hf.upper 1)
        (Finset.sum_nonneg fun _ _ => hf.nonneg ..) hC.le) hB

theorem upper (h : Magnetic ν S z μ Δ) (b : ℕ) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ {i k j : ℕ} {o r : Site} {c : ℝ} {F G : Weights},
      i+b+10 ≤ j → k+b+10 ≤ j → Packet i b o c C F → Packet k b r c C G →
      Cross j (patch i b o) (patch k b r) →
      reading ν (patch i b o) (patch k b r) F G ≤ D * Box.cost ν i k j := by
  obtain ⟨H,hH,hu⟩ := Split.upper h
  obtain ⟨D,hD,hs⟩ := Split.shift h (b+1)
  have hp := zero_lt_one.trans_le hD
  refine ⟨C^2 * (C^2 * (D*D*H)), by positivity, ?_⟩
  intro i k j o r c F G hi hk hf hg hc
  have hcost := Box.cost_pos h.free i k j
  have hshift : rate ν i * rate ν k ≤ D*D * (rate ν (i+(b+1)) * rate ν (k+(b+1))) := by
    rw [mul_mul_mul_comm D]
    exact mul_le_mul (hs i).2.2.2.1 (hs k).2.2.2.1 (rate_pos h.free k).le
      (mul_pos hp (rate_pos h.free _)).le
  rw [reading_eq, mul_assoc (C^2) (C^2 * _), mul_assoc (C^2) (D*D*H)]
  refine mix_le hg hC (by positivity) fun x hx t ht =>
    mix_le hf hC (by positivity) fun u hu' v hv => ?_
  have he := (hu (i+(b+1)) j (by omega) x t u v (hc x hx u hu') (hc x hx v hv)
    (hc t ht u hu') (hc t ht v hv) (diameter hu' hv)).2.2 (k+(b+1)) (by omega) (diameter hx ht)
  rw [Box.cost, Box.single, div_div]
  exact Triple.pay (mul_pos (rate_pos h.free i) (rate_pos h.free k)) (nonneg h.free ..)
    (sq_nonneg _) (mul_pos hp hp).le hshift le_rfl he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Sample
