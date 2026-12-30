module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum the signed defect against a normalized test of arbitrary radius.
The factor due to the radius is uniform in the terminal time. -/

public section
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

theorem terms {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ d > (0:ℝ), ∀ a : ℕ, ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t b c : ℕ} {K : Channel (width r) A} {q p : ℕ → Letters A} {κ ε δ : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (h : Interval ν hc κ ε L₀ t b c δ p q)
      (hs : N ≤ s), (0:Site) ∉ K.cell → 0 < r → ε ≤ η → t ≤ s → 4 ≤ s → exp t ≤ 1+(s:ℝ) →
      ∀ {B ρ : ℝ} {F : ℕ → Reverse.Row A s} {V : ℕ → ∀ r, Word A r → ℝ},
      0 ≤ B → 0 ≤ ρ → B*exp (-(d*t)) ≤ ρ → Reverse.Cost (q t) k a B (F t) →
      (∀ i < t, Reverse.Cost (q i) k a ρ (defect hc hκ h.right F V i)) →
      ∀ f : Test A N, normAt (q 0) (2*k) f ≤ 1 →
      |F 0 (lift hs f) - ∑ i ∈ range t, charge hc hκ h.right s V i
        (Spatial.clipped hc hκ h.right hs f i)| ≤ C*ρ*(1+N)^(a+1) := by
  obtain ⟨η,hη,L₀,h⟩ := Reverse.charge hν
  refine ⟨η,hη,L₀,fun k hk => ?_⟩
  obtain ⟨d,hd,h⟩ := h k hk
  refine ⟨d,hd,fun a => ?_⟩
  obtain ⟨P,hP,h⟩ := h a
  have hd₀ := sub_pos.mpr (Sensor.ratio (γ := 0) hd)
  refine ⟨P+P*(1-exp (-(d-0)))⁻¹,by positivity,?_⟩
  intro A _ _ _ _ r N s t b c K q p κ ε δ hc hκ hI hs ho hr hε ht hs' he B ρ F V hB hρ hb hF hV f hf
  let Q := P*(1+(N:ℝ))^(a+1)
  have hQ : 0 < Q := by unfold Q; positivity
  have hcost {i : ℕ} (hi : i ≤ t) {R : ℝ} {Y : Reverse.Row A s}
      (hR : 0 ≤ R) (hY : Reverse.Cost (q i) k a R Y) :
      |Y (Spatial.clipped hc hκ hI.right hs f i)| ≤ Q*R*exp (-(d*i)) := by
    have hex : exp i ≤ 1+(s:ℝ) := (Real.exp_le_exp.mpr (Nat.cast_le.mpr hi)).trans he
    have h₁ := h hc hκ hI.right hs ho hr hε hI.initial (fun j hj => (hI.step j hj).2)
      hi (hi.trans ht) hs' hex hR hY f
    refine (h₁.trans (mul_le_of_le_one_right (by positivity) hf)).trans_eq ?_
    unfold Q
    ring
  rw [telescope]
  refine (abs_add_le _ _).trans (le_trans ?_ (le_of_eq
    (show Q*ρ+Q*ρ*(1-exp (-(d-0)))⁻¹ = _ by unfold Q; ring)))
  refine add_le_add ((hcost le_rfl hB hF).trans ?_) ?_
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hQ.le
  rw [← Real.norm_eq_abs]
  refine Sensor.partial_bound (mul_nonneg hQ.le hρ) hd t fun i hi => ?_
  rw [Real.norm_eq_abs,← Real.exp_natCast_mul,sub_zero,show (i:ℝ)* -d = -(d*i) by ring]
  exact hcost hi.le hρ (hV i hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
