module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Posterior.Uniform

/-! Choose a common test exponent, cutoff and decay for finitely many coefficients of one family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

namespace Posterior

open MeasureTheory Filter Finset NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers posterior)
open Actual.Update.Dual (Priced reading reading_apply)
open Actual.Update.Ring (Step input span)
open Actual.Reverse (Row Test normAt lift)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m d k n M N : ℕ} {K : Channel (width m) A} {p q : Letters A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η δ C D ρ : ℝ}

set_option maxHeartbeats 750000

open Meet.Green (discount discount_pos)

variable {X : Type} [NormedAddCommGroup X] {l : Filter ℕ} {R : ℕ → ℕ}
    {u v : ℕ → ℕ → Letters A} {U W : ℕ → X → ℕ → Rule A}


def Together (l : Filter ℕ) (R : ℕ → ℕ) (u v : ℕ → ℕ → Letters A)
    (k d : ℕ) (Z : ℕ → ℕ → X → ℕ → Rule A) :=
  ∃ r a P : ℕ, 2 ≤ r ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
    ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ j ≤ d,
      Paid (u s i) (v s i) k r a P c (C*discount γ (i-R s)) (Z j s x i)

theorem collect {Z : ℕ → ℕ → X → ℕ → Rule A} (h : ∀ j, Uniform l R u v k (Z j)) (d : ℕ) :
    Together l R u v k d Z := by
  induction d with
  | zero =>
    obtain ⟨r,a,P,hr,c,hc,h⟩ := h 0
    refine ⟨r,a,P,hr,c,hc,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h⟩ := h γ hγ
    exact ⟨C,hC,h.mono fun s h x hx i hi j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact h x hx i hi⟩
  | succ d ih =>
    obtain ⟨r,a,P,hr,c,hc,h₁⟩ := ih
    obtain ⟨t,b,Q,_,e,he,h₂⟩ := h (d+1)
    refine ⟨max r t,max a b,max P Q,hr.trans (le_max_left ..),min c e,lt_min hc he,fun γ hγ => ?_⟩
    obtain ⟨C,hC,h₁⟩ := h₁ γ hγ
    obtain ⟨D,hD,h₂⟩ := h₂ γ hγ
    refine ⟨C+D,add_pos hC hD,?_⟩
    filter_upwards [h₁,h₂] with s h₁ h₂ x hx i hi j hj
    rw [add_mul]
    rcases hj.eq_or_lt with rfl|hj
    · exact (h₂ x hx i hi).mono (le_max_right ..) (le_max_right ..) (le_max_right ..)
        (min_le_right ..) (mul_pos hD (discount_pos ..))
        (le_add_of_nonneg_left (mul_pos hC (discount_pos ..)).le)
    exact (h₁ x hx i hi j (Nat.le_of_lt_succ hj)).mono
      (le_max_left ..) (le_max_left ..) (le_max_left ..)
      (min_le_left ..) (mul_pos hC (discount_pos ..))
      (le_add_of_nonneg_right (mul_pos hD (discount_pos ..)).le)

end Posterior

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
