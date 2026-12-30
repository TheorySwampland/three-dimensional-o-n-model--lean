module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Budget
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The conditional expectation of a local function of the spins given
all letters. Its layers decay exponentially with constants which depend
on one bounded moment of the function only. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2

theorem moment_joint {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L : ℕ} {ν : ProbabilityMeasure Ω} (P : Sensor A 0 L) {F : Ω → ℝ} (hF : Measurable F) (g : ℝ → ℝ)
    (hg : Measurable g) :
    (∫ q, g (lift (fun _ : Site → A => F) q) ∂joint (reader P) ν) = ∫ σ, g (F σ) ∂ν.toMeasure := by
  have h := Spin.hidden (U := reader P) (μ := ν)
  have h₁ := integral_map h.measurable.aemeasurable
    (hg.comp hF).aestronglyMeasurable (μ := joint (reader P) ν)
  rw [h.map_eq] at h₁
  exact h₁.symm

theorem image_budget {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k → ∃ d₀ > (0:ℝ), ∀ (K : ℕ) (M : ℝ), 1 ≤ M → ∃ D₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ' : ℝ} (h : Reported ν p P κ δ') {F : Ω → ℝ},
      δ' ≤ δ → Supported (K*(2*L+1)) F → (∫ σ, |F σ|^(4*k) ∂ν.toMeasure) ≤ M →
      Decays p (2*k) d₀ D₀ (canon h.entries_pos (h.vector fun _ => F)) := by
  obtain ⟨δ,hδ,htail⟩ := vector_tail hν
  refine ⟨δ,hδ,fun k hk => ?_⟩
  obtain ⟨C,hC,c,hc,h₁⟩ := htail k hk
  have hrate : exp (-(c/2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hc])
  have hrate' : 0 < 1-exp (-(c/2)) := sub_pos.mpr hrate
  refine ⟨c/2,by positivity,fun K M hM => ?_⟩
  let r₀ := 2*K+32
  let D := C*M*exp c + 2*M*exp (c*(r₀+1))
  have hD : 0 < D := by positivity
  refine ⟨D*(1-exp (-(c/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ _ L p P κ δ' h F hδ' hF hm
  let H : (Site → A) → Ω → ℝ := fun _ => F
  let V := h.vector H
  have hH : Centered L K H := supported_centered hF
  have hk₂ : 1 ≤ 2*k := by omega
  have hmom : (∫ q, |lift H q|^(4*k) ∂joint (reader P) ν) ≤ M :=
    (moment_joint P hF.measurable (fun x => |x|^(4*k)) (measurable_abs.pow_const _)).trans_le hm
  have hV : MemLp V (2*k : ℕ) p.toMeasure ∧ lpNorm V (2*k : ℕ) p.toMeasure ≤ M := by
    obtain ⟨a₁,a₂⟩ := h.vector_moment hH.toLocal (show 0 < 4*k by omega)
    refine lp_exponent (show 2*k ≤ 4*k by omega) ⟨a₁,?_⟩
    refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (show 4*k ≠ 0 by omega)).mp ?_
    exact (a₂.trans hmom).trans (le_self_pow₀ hM (by omega))
  have hl (n : ℕ) := lp_localize h.entries_pos hk₂ (box n) hV
  refine canon_decays h.entries_pos V hc ?_ fun r => ?_
  · refine (hl 0).2.trans ?_
    have h₃ : 1 ≤ exp (c*(r₀+1)) := Real.one_le_exp (by positivity)
    have h₄ : 0 ≤ C*M*exp c := by positivity
    unfold D
    nlinarith only [h₃,h₄,hM]
  by_cases hr : r₀ ≤ r
  · refine (h₁ h hδ' hH hM hmom hr (Nat.le_succ r)).trans ?_
    have h₅ : exp (-(c*r)) = exp c*exp (-(c*(r+1 : ℕ))) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h₅,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.exp_pos _).le
  · have a₁ := (lp_add hk₂ (hl (r+1)) (lp_neg (hl r))).2
    rw [← sub_eq_add_neg] at a₁
    refine le_trans a₁ ?_
    have h₃ : 1 ≤ exp (c*(r₀+1))*exp (-(c*(r+1 : ℕ))) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h₄ : (r:ℝ) ≤ r₀ := by exact_mod_cast (not_le.mp hr).le
      push_cast at h₄ ⊢
      nlinarith only [h₄,hc]
    have h₅ : 0 ≤ C*M*exp c*exp (-(c*(r+1 : ℕ))) := by positivity
    calc
      M+M ≤ 2*M*(exp (c*(r₀+1))*exp (-(c*(r+1 : ℕ)))) := by nlinarith only [h₃,hM]
      _ ≤ _ := by
        unfold D
        linarith only [h₅]

/-- The projection on the letters of a box is close to the vector. -/
theorem prefix_error {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (hp : ∀ S x, 0 < entries p S x) {V : Hilbert p} {d D : ℝ} (hd : 0 < d)
    (hf : Decays p 2 d D (canon hp V)) (n : ℕ) :
    ‖V - (Hilbert.sample p hp).localize (box n) V‖ ≤ D*exp (-(d*(n+1:ℕ))) := by
  have h₁ := Feedback.cutoff_error (k := 1) hd le_rfl hf (16*n)
  have h₂ := (canon_hasSum hp V hd le_rfl hf).tsum_eq
  rw [Feedback.summed,h₂,Feedback.cutoff,Nat.mul_div_cancel_left n (by norm_num),canon_sum] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
