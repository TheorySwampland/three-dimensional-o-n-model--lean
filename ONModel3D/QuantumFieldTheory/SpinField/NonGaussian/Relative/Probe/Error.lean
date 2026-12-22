module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe.Free

/-! Choose the radius of the deletion before the scale and the volume. An arbitrary small multiple of the susceptibility pays for the six reflected masses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe

open Filter MeasureTheory Bridge Threshold
open Bridge.Prediction Bridge.Marked
open scoped ENNReal Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {Λ : Finset Site} {o : Site} {R r : ℕ} {a b : ↥Λ} {T Y : Finset ↥Λ}
  {m α : ℝ} {q : ↥Λ → ℝ}
local notation "G" => freeGraph betaChi_pos.le Λ
open Critical (pointDecayConstant pointDecayConstant_pos)
variable {ε C : ℝ}

theorem tiny (hν : IsFreeBoundaryState betaChi ν) (hε : 0 < ε) :
    ∃ L : ℕ, 16 ≤ L ∧ ∀ r : ℕ, 0 < r →
      (r:ℝ)^3 * (12 * axial ν (L*r)) ≤ ε * boxSum ν r := by
  have hc := pointDecayConstant_pos
  obtain ⟨B,hB,he⟩ := Qualification.fixed_axial_drop hν
    (by positivity : 0 < 12 * pointDecayConstant / ε)
  refine ⟨B+16,by omega,fun s hs => ?_⟩
  have hx := axial_antitone hν (Nat.mul_le_mul_right s (show B ≤ B+16 by omega))
  have hf := ((mul_le_mul_of_nonneg_left hx
    (by positivity : 0 ≤ 12 * pointDecayConstant / ε)).trans (he s hs)).trans
    (axial_upper hν hs)
  field_simp at hf
  linarith only [hf]

theorem absorb {a b P M : ℝ} {X : ℝ≥0∞} (hε : 0 < ε) (hC : 0 < C) (hb : 0 ≤ b)
    (hp : 0 ≤ P) (hM : 0 ≤ M) (hα : α = ε / C) (hX : X ≤ ENNReal.ofReal (C * P))
    (hm : M ≤ α*ε*P)
    (h : ENNReal.ofReal (2*α) * ENNReal.ofReal a ≤
      ENNReal.ofReal (2*α) * ENNReal.ofReal b + ENNReal.ofReal (α^2) * X + ENNReal.ofReal M) :
    a ≤ b + ε * P := by
  have ha : 0 < α := hα ▸ div_pos hε hC
  have ht := h.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_right hX (ENNReal.ofReal (α^2)))) le_rfl)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) hM,ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
  have he : α^2 * (C*P) = α*ε*P := by rw [hα]; field_simp
  rw [he] at ht
  apply le_of_mul_le_mul_left _ (show 0 < 2*α by positivity)
  linarith only [ht,hm]

theorem removed (hν : IsFreeBoundaryState betaChi ν)
    (hq : 0 ≤ q) (hu : q ≤ 1)
    (hclean : ∀ i : ↥Λ, i.val-o ∈ box R → q i = 1) (hy : ∀ y ∈ Y, q y = 1)
    (ha : a.val-o ∈ box R) (hε : 0 < ε) (hC : 0 < C) (hm : 0 < m)
    (hface : ∀ b ∈ T, ∀ e : Side,
      through G (observedSites Λ (face o R e)) a b ≤ ENNReal.ofReal (2*axial ν R))
    (hcost : (T.card:ℝ) * (12 * axial ν R) ≤ (ε/C)*ε*boxSum ν r)
    (h₂ : (∑ b ∈ T, total G 1 a b (fun p => ENNReal.ofReal (unitTime Y m p ^ 2))) ≤
      ENNReal.ofReal (C * boxSum ν r)) :
    Trial.markMass G 1 a T Y / m ≤ Trial.markMass G q a T Y / m + ε * boxSum ν r :=
  absorb hε hC (div_nonneg (Trial.markMass_nonneg G hq a T Y) hm.le) (boxSum_pos hν r).le
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (axial_nonneg hν R)))
    rfl h₂ hcost (mark_cut hq hu hclean hy ha (div_pos hε hC).le hm hface hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Probe
end
