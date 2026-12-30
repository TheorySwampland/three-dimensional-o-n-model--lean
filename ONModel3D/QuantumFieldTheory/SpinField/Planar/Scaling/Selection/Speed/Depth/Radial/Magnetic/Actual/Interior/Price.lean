module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform interior estimate for the signed reverse law from a small
representative of its potential and a small reverse defect. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open NonGaussian

def Price (ν : ProbabilityMeasure (SpinConfiguration 2)) (η : ℝ) (L k : ℕ) (ω γ₀ : ℝ) : Prop :=
  ∀ d > (0:ℝ), ∀ r a₀ a : ℕ, 4 ≤ a → ∀ R > (0:ℝ), ∀ C₀ > (0:ℝ),
  ∃ C > (0:ℝ), ∃ H ≥ (1:ℝ),
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {K : Channel (width r) A} {κ ε δ y γ S : ℝ} {t j b s : ℕ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hI : Interval ν hc κ ε L t j b δ q q)
    (hh : ∀ i, Homogeneous (q i)) (V : ℕ → ∀ r, Word A r → ℝ) (F : ℕ → Reverse.Row A s),
    (0:Site) ∉ K.cell → 0 < r → ε ≤ η → 0 < y → y ≤ 1 → γ ≤ γ₀ → 0 ≤ S →
    t ≤ s → 4 ≤ s → exp t ≤ 1+(s:ℝ) → (t:ℝ) ≤ C₀*(1-log y) →
    H*(1+(y^3)⁻¹+(1-log y)) ≤ s → y⁻¹*exp (-(ω*t)) ≤ R*y^((3:ℝ)/2) →
    Feedback.Represented hh k 27 d (y^(-(a₀:ℝ))) t γ S V →
    Reverse.Cost (q 0) k a y⁻¹ (F 0) → Reverse.Cost (q t) k a y⁻¹ (F t) →
    (∀ i < t, Reverse.Cost (q i) k a (R*y^((3:ℝ)/2)) (defect hc hκ hI.right F V i)) →
    Reverse.Cost (q 0) (2*k) (a+1) (C*(S+y^((3:ℝ)/2))) (F 0)

theorem price {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ ω > (0:ℝ), ∃ γ₀ > (0:ℝ),
      Price ν η L k ω γ₀ := by
  obtain ⟨η₁,hη₁,L₁,ht⟩ := terms hν
  obtain ⟨η₂,hη₂,L₂,γ₀,hγ₀,hs⟩ := series hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,max L₁ L₂,fun k hk => ?_⟩
  obtain ⟨ω,hω,ht⟩ := ht k hk
  refine ⟨ω,hω,γ₀,hγ₀,fun d hd r a₀ a ha R hR C₀ hC₀ => ?_⟩
  obtain ⟨C₁,hC₁,ht⟩ := ht a
  obtain ⟨C₂,hC₂,H,hH,hs⟩ := hs d hd r a₀ C₀ hC₀
  refine ⟨C₁*R+C₂+1,by positivity,H,hH,?_⟩
  intro A _ _ _ _ K κ ε δ y γ S t j b s q hc hκ hI hh V F ho hr hε hy hy' hγ hS
    hts h4 hex htime hsize hter hv h₀ hF hdef
  let τ := y^((3:ℝ)/2)
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : y^2 ≤ τ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy hy' (by norm_num)
  let P := C₁*(R*τ)+C₂*(S+y^2)
  have hP : 0 < P := by unfold P; positivity
  have hp : P+y^2 ≤ (C₁*R+C₂+1)*(S+τ) := by
    unfold P
    linarith only [hS,hτ',mul_le_mul_of_nonneg_left hτ' hC₂.le,mul_nonneg (mul_pos hC₁ hR).le hS]
  refine Reverse.Cost.mono (extend hy (by omega) hH hP.le hsize h₀ ?_)
    (by positivity) le_rfl le_rfl hp
  intro N h hsmall f hf hb
  have h₁ := ht hc hκ (Feedback.interval_lower hI (le_max_left _ _)) h ho hr
    (hε.trans (min_le_left _ _)) hts h4 hex (by positivity) (by positivity) hter hF hdef f hf
  have h₂ := hs hc hκ (Feedback.interval_lower hI (le_max_right _ _)) h ho hr
    (hε.trans (min_le_right _ _)) hy hy' htime hsmall hk hγ hS hh V hv f
    ((Reverse.normAt_mono _ (by omega) _).trans hf) hb
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h₁)).trans ?_
  unfold P τ
  rw [add_mul]
  refine add_le_add le_rfl (h₂.trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by omega)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
