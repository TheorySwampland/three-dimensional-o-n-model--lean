module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Full
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Build a measurable receipt for each scale and sum the
corresponding upper integrals. All charges at all cutoffs use the
same initial and final chamber maps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing

open Set Real Filter MeasureTheory Biarc
open Strong.Hinge (Priced)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {X : H}
    {l₀ δ t L C w x l : ℝ}

local notation "ν" => (volume.restrict launch)

theorem receipt (hl : Duration l) (hw : w ∈ Biarc.small) (h : Size l₀ δ t L)
    (hc : 0 ≤ C) (hp : Priced X M l₀ δ C) :
    ∃ v : ℝ × ℝ → ℝ, AEMeasurable v ν ∧
      (∀ᵐ p ∂ν, Receipt X M p (pair w l p) t L C (v p)) ∧
      (∫⁻ p, ENNReal.ofReal (9*v p) ∂ν) ≤ ENNReal.ofReal (10^77*C*weight L) := by
  obtain ⟨β,hm,hi,hn,hu,ha⟩ := amount_average h hc hp
  have hL := (weight_pos h.unit).le
  have he : 0 ≤ 10^73*C*weight L := by positivity
  obtain ⟨hf,hg,hb⟩ := bill_image hl hw (left_mem_Icc.mpr hl.pos.le) hm hi hn he hu ha
  obtain ⟨hf',hg',hb'⟩ := bill_image hl hw (right_mem_Icc.mpr hl.pos.le) hm hi hn he hu ha
  simp only [pair_zero] at hf hg hb
  refine ⟨fun p => row β p + row β (pair w l p),hf.add hf',?_,?_⟩
  · filter_upwards [hg,hg'] with p h₁ h₂
    refine ⟨h.anchor,h₁.1.mono ?_,h₁.2.mono ?_,h₂.1.mono ?_,h₂.2.mono ?_⟩ <;>
      unfold row <;> linarith only [hn p.1,hn p.2,hn (pair w l p).1,hn (pair w l p).2]
  have hs (p : ℝ × ℝ) : 0 ≤ row β p := add_nonneg (hn _) (hn _)
  simp only [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9),ENNReal.ofReal_add (hs _) (hs _)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_add_left' hf.ennreal_ofReal]
  refine (mul_le_mul_of_nonneg_left (add_le_add hb hb') bot_le).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 9)]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_nonneg hc hL])

theorem arm_integral (hl : Duration l) (hw : w ∈ Biarc.small) (h : Size l₀ δ t L)
    (hc : 0 ≤ C) (hp : Priced X M l₀ δ C) (hx : x < 0) (hx' : -x ≤ L) :
    ∃ v : ℕ → ℝ × ℝ → ℝ, (∀ᵐ p ∂ν, ∀ n, Receipt X M p (pair w l p) t (scale x n) C (v n p)) ∧
      AEMeasurable (fun p => cost (fun n => v n p)) ν ∧
      (∫⁻ p, cost (fun n => v n p) ∂ν) ≤ ENNReal.ofReal (10^91*C*weight L) := by
  choose v hm ha hu using fun n => receipt hl hw
    (h.shrink ⟨scale_pos hx n,(scale_le hx n).trans hx'⟩) hc hp
  have he (n : ℕ) : AEMeasurable (fun p => ENNReal.ofReal (9*v n p)) ν :=
    (aemeasurable_const.mul (hm n)).ennreal_ofReal
  refine ⟨v,ae_all_iff.mpr ha,?_,?_⟩
  · unfold cost
    exact AEMeasurable.tsum he
  unfold cost
  rw [lintegral_tsum he]
  have hL := (weight_pos h.unit).le
  have ht := (hasSum_geometric_of_lt_one decay_mem.1.le decay_mem.2).mul_right
    (10^77*C*weight L)
  refine (tsum_le_tsum (g := fun n => ENNReal.ofReal
    (decay^n*(10^77*C*weight L))) fun n => (hu n).trans (ENNReal.ofReal_le_ofReal ?_)).trans ?_
  · linarith only [mul_le_mul_of_nonneg_left
      (weight_series hx hx' (h.small.2.trans (by norm_num)) n) hc]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n =>
    mul_nonneg (pow_nonneg decay_mem.1.le n) (by positivity)) ht.summable,ht.tsum_eq]
  have hh : (1-decay)⁻¹ = 2*10^13 := by norm_num [decay,ratio]
  rw [hh]
  exact ENNReal.ofReal_le_ofReal (by linarith only [mul_nonneg hc hL])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing
end
