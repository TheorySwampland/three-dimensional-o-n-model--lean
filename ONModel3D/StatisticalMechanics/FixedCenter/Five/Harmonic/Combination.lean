module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Upper

/-! Combining homogeneous pressure bounds with the same exponent by convexity.
These operations preserve the eventual-in-volume quantifier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open Filter MeasureTheory PhaseDiagram
open Large.Angle (mean_action)
open Large.Charge (mean_rotated)

variable {N : ℕ+} {β q : ℝ} {F G : Spin N → ℝ}

theorem Upper.zero (β q : ℝ) : Upper (N := N) β q (fun _ => 0) := by
  refine ⟨continuous_const, 1, one_pos, fun s hs => ?_⟩
  filter_upwards with k
  simp only [moment, mean_action, Finset.sum_const_zero, mul_zero, Real.exp_zero,
    integral_const, probReal_univ, one_smul]
  exact Real.one_le_exp (by positivity)

theorem Upper.scale (h : Upper β q F) {a : ℝ} (ha : 0 < a) :
    Upper β q (fun x => a * F x) := by
  obtain ⟨hF, C, hC, hc⟩ := h
  refine ⟨hF.const_mul _, C * a ^ q, by positivity, fun s hs => ?_⟩
  filter_upwards [hc (a * s) (mul_pos ha hs)] with k hk
  rw [Real.mul_rpow ha.le hs.le, ← mul_assoc C] at hk
  simpa only [moment, ← Finset.mul_sum, mul_assoc, mul_left_comm s] using hk

theorem Upper.add (h : Upper β q F) (h' : Upper β q G) : Upper β q (fun x => F x + G x) := by
  obtain ⟨hF, C, hC, hc⟩ := h
  obtain ⟨hG, D, hD, hd⟩ := h'
  refine ⟨hF.add hG, (C + D) * 2 ^ q, by positivity, fun s hs => ?_⟩
  filter_upwards [hc (2*s) (by positivity), hd (2*s) (by positivity)] with k hk hk'
  let μ := (torusLaw N β (dyadicProjection k)).toMeasure
  let A (F : Spin N → ℝ) (σ : DyadicTorus k → Spin N) := s * ∑ x, F (σ x)
  let L := Real.exp ((C + D) * 2 ^ q * s ^ q * Fintype.card (DyadicTorus k))
  have ha {W : Spin N → ℝ} (hW : Continuous W) : Continuous (A W) :=
    (continuous_finsetSum _ fun x _ => hW.comp (continuous_apply x)).const_mul _
  have hb {W : Spin N → ℝ} {B : ℝ} (hB : B ≤ C + D)
      (hw : moment β W (2*s) k ≤ Real.exp (B * (2*s) ^ q * Fintype.card (DyadicTorus k))) :
      (∫ σ, Real.exp (2 * A W σ) ∂μ) ≤ L := by
    have hl := hw.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hB (by positivity)) (by positivity)))
    rw [moment, mean_action, Real.mul_rpow zero_le_two hs.le] at hl
    simpa only [L, A, μ, mul_assoc] using hl
  have hu := integral_exp_add_le (ha hF) (ha hG)
    (hb (le_add_of_nonneg_right hD.le) hk) (hb (le_add_of_nonneg_left hC.le) hk')
  simpa only [L, A, μ, moment, mean_action, Finset.sum_add_distrib, mul_add] using hu

theorem Upper.sum {ι : Type*} (S : Finset ι) (W : ι → Spin N → ℝ)
    (h : ∀ e ∈ S, Upper β q (W e)) : Upper β q (fun x => ∑ e ∈ S, W e x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Upper.zero (N := N) β q
  | @insert e S he ih =>
    exact ((h e (Finset.mem_insert_self _ _)).add (ih fun i hi =>
      h i (Finset.mem_insert_of_mem hi))).congr fun x => by rw [Finset.sum_insert he]

theorem Upper.rotate (h : Upper β q F) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    Upper β q (fun x => F (rotateSpin U x)) := by
  obtain ⟨hF, C, hC, hc⟩ := h
  refine ⟨hF.comp (rotateSpin U).continuous, C, hC, fun s hs => ?_⟩
  filter_upwards [hc s hs] with k hk
  rw [moment, ← mean_rotated β (dyadicProjection k) U] at hk
  exact hk

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
