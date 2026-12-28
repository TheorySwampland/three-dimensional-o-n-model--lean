module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart.Definition

/-! Choose a common separation exponent before fixing the weight
cap. This yields the deterministic and stopped costs in the
ordinary row units of the periodic graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer

open MeasureTheory NonGaussian
open Bridge.Chain.Adaptive (axisStep)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Twist.Row.Region (graph place)
open Twist.Row.Jump (mean)

theorem choose {κ : ℝ} (hκ : 0 < κ) :
    ∃ B ≥ (1:ℕ), ∀ t₀ : ℕ, ∀ U ≥ (1:ℝ), ∀ A ≥ (0:ℝ), ∀ W' > (0:ℝ),
      ∀ G > (0:ℝ), ∀ C ≥ (0:ℝ), ∃ L > (0:ℝ), ∃ K₀ ≥ (1:ℝ),
      ∀ i j k : ℕ, ∀ {P : Side} (o : Cube P) (q : Cube P → ℝ) (y : Cube P),
      let S := Chart.arrival o q y
      let K := (2:ℝ)^k / 2^j
      i ≤ j → j ≤ k → K₀ ≤ K → (2:ℝ)^i * K^B ≤ (2:ℝ)^k →
      unit (2^k) ≤ G * K^2 * unit (2^j) →
      ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {γ W : ℝ},
      Single ν S k (unit (2^k)) γ κ W C t₀ → Bad ν S k γ W t₀ →
      S.o = 0 → γ ≤ 1 → 1 ≤ W → 0 ≤ S.q → row S (window k) ≤ S.row k →
      S.row k ≤ W' * row S (window k) →
      (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {a : Ω → S.I} {p : Ω → S.I → ℝ},
        Dominated S.graph S.q S.a μ a p → ∀ e : Ω → Site → ℝ,
        (∀ᵐ ω ∂μ, ∀ x ∈ window k, 0 ≤ e ω x ∧ e ω x ≤ 1) →
        (∀ᵐ ω ∂μ, ∑ x ∈ window k, e ω x ≤ K * ((2:ℝ)^j)^3) →
        (∀ᵐ ω ∂μ, Pads ν S k i (window k) (p ω) (e ω) (fun x => x + axisStep i)) →
        Paid μ (fun ω => future S.graph (window k) S.P (a ω) (p ω) (e ω))
          (A * K^power * unit (2^j) * S.row k)) →
      Estimate L U B (2^k) (2^j) o q y := by
  obtain ⟨b,hb,hb'⟩ := exponent hκ
  refine ⟨b+1,by omega,?_⟩
  intro t₀ U hU A hA W' hW' G hG C hC
  let L := 1 + U * (A + total κ C * G) * W'
  have hL : U * (A + total κ C * G) * W' ≤ L := le_add_of_nonneg_left zero_le_one
  have hC' := hC.trans (cost_le hκ hC)
  refine ⟨L,by unfold L; positivity,max U (2^t₀),hU.trans (le_max_left ..),?_⟩
  intro i j k P o q y S K hij hjk hk hgap hm ν γ W hs hd ho hγ hW hq hy hr hgood
  obtain ⟨hu,h₀⟩ := max_le_iff.mp hk
  have hk' := hU.trans hu
  obtain ⟨t,ht,ht',he⟩ := index hb hjk (show K = (2:ℝ)^k/2^j from rfl) h₀ hgap
  have hM : 0 ≤ unit (2^k) := (unit_pos (one_le_pow₀ one_le_two)).le
  have hY : 0 ≤ unit (2^j) := (unit_pos (one_le_pow₀ one_le_two)).le
  have hS : 0 ≤ S.row k := Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..
  have hR : 0 ≤ row S (window k) := Finset.sum_nonneg fun _ _ => Bridge.response_nonneg ..
  have hrow : ((box (3*2^k)).card:ℝ) * mean (graph P) q (place o) (box (3*2^k)) y =
      row S (window k) := (Stay.sum_eq_mean (graph P) (place o) y (2^k) q).symm
  have hW₀ := zero_le_one.trans hW
  constructor
  · intro D hD hsize
    have hD' : (D.card:ℝ) ≤ ((2:ℝ)^k)^3 * U / K^(b+1) := by
      simpa only [K,Nat.cast_pow,Nat.cast_two] using hsize
    rw [hrow]
    have hbound := hs.small hd ho hγ hκ hW₀ hC hM
      (i := k-t) (t := t) (by omega) ht hq hy hD (hD'.trans (size hγ hW (by positivity) hk' hu he))
    exact hbound.trans (budgets hκ hb' hC hG.le hA hU hY hk' he.ge hm hS hR hr hL).1
  intro Ω _ μ a p d hdom hweight
  have hw : ∀ᵐ ω ∂μ, ∑ x ∈ window k, d ω x ≤ U * (K * ((2:ℝ)^j)^3) := by
    filter_upwards [hweight] with ω hω
    simpa only [window,K,Nat.cast_pow,Nat.cast_two,mul_assoc] using hω.2
  have hbound := hs.variable_choice hd ho hγ hκ hW₀ hC hM
    (Nat.add_sub_of_le (hij.trans hjk)) (ht.trans ht') hdom (zero_lt_one.trans_le hU)
    (hweight.mono fun _ hω => hω.1) hw (hgood hdom)
  have hl : K^b ≤ (2:ℝ)^(k-i) := he.ge.trans (pow_le_pow_right₀ one_le_two ht')
  rw [hrow,Nat.cast_pow,Nat.cast_pow,Nat.cast_two]
  exact hbound.bound.trans (ENNReal.ofReal_le_ofReal
    (budgets hκ hb' hC hG.le hA hU hY hk' hl hm hS hR hr hL).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Layer
end
