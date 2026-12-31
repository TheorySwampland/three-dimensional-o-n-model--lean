module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A fixed positive-area rectangle of endpoint curvatures suffices
for every interior comparison. Choose the endpoints only after
summing all terminal and cut expenses. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Filter MeasureTheory Biarc Wing
open Strong.Hinge (Priced)
open Pivot.Tent (arm)
open scoped ENNReal

def sample := Icc (-5:ℝ) (-4) ×ˢ Icc (-1:ℝ) (-(1/2))

theorem sample_inside : sample ⊆ launch := by
  intro p hp
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hp
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,le_trans ?_ (neg_le_abs _)⟩ <;>
    linarith only [h₁,h₂,h₃,h₄]

theorem sample_volume : volume sample = ENNReal.ofReal (1/2) := by
  rw [sample,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

local notation "ν" => (volume.restrict launch)

theorem draw {P : ℝ × ℝ → Prop} {f : ℝ × ℝ → ℝ≥0∞} {B : ℝ}
    (hB : 0 < B) (hp : ∀ᵐ p ∂ν, P p) (hf : (∫⁻ p, f p ∂ν) ≤ ENNReal.ofReal B) :
    ∃ p ∈ sample, P p ∧ f p ≤ ENNReal.ofReal (4*B) := by
  by_contra hn
  have he : ∀ᵐ p ∂volume.restrict sample, ENNReal.ofReal (4*B) ≤ f p := by
    filter_upwards [ae_restrict_mem (show MeasurableSet sample from
      measurableSet_Icc.prod measurableSet_Icc),
      hp.filter_mono (ae_mono (Measure.restrict_mono sample_inside le_rfl))] with p h h'
    exact le_of_not_ge fun hh => hn ⟨p,h,h',hh⟩
  have hi := (lintegral_mono_ae he).trans ((lintegral_mono_set sample_inside).trans hf)
  rw [lintegral_const,Measure.restrict_apply_univ,sample_volume,← ENNReal.ofReal_mul
    (by positivity)] at hi
  exact (ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by linarith only [hB],by positivity⟩).not_ge hi

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {X : H} {l l₀ δ t C : ℝ}

def ArmBills (X : H) (M : Set ℂ → VonNeumannAlgebra H) (t l C : ℝ)
    (p : ℝ × ℝ) (v : ℕ → ℝ) :=
  ∀ n, t ∈ Icc (10^16*scale (-l) n) arm ∧
    Amount X M t (scale (-l) n) C p.1 (v n) ∧ Amount X M t (scale (-l) n) C p.2 (v n)

theorem sample_bills (h : Size l₀ δ t l) (hc : 0 ≤ C) (hp : Priced X M l₀ δ C)
    {d : ℝ} (hd : Duration d) :
    ∃ v : ℕ → ℝ × ℝ → ℝ, (∀ᵐ p ∂ν, ArmBills X M t l C p (fun n => v n p)) ∧
      AEMeasurable (fun p => Wing.cost (fun n => v n p)) ν ∧
      (∫⁻ p, Wing.cost (fun n => v n p) ∂ν) ≤ ENNReal.ofReal (10^91*C*Wing.weight l) := by
  obtain ⟨v,hv,hm,hi⟩ := arm_integral hd (show (0:ℝ) ∈ Biarc.small from ⟨le_rfl,by norm_num⟩)
    h hc hp (neg_neg_of_pos h.small.1) (by rw [neg_neg])
  exact ⟨v,hv.mono (fun _ hh n => ⟨(hh n).scale,(hh n).left,(hh n).right⟩),hm,hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
