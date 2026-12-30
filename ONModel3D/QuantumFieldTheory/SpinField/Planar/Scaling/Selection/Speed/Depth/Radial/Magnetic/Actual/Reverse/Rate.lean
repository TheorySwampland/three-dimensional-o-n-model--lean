module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Feedback
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Center
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One uniform reverse estimate for first computing the detector
offset, then reading the full solution with that offset. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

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
open Meet.Green NonGaussian Real

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k a o : ℕ} {d γ C P B : ℝ} (D : Detector A X) (hN : D.sites ⊆ box N) (hs : N ≤ s)

theorem center_bound {p : Letters A} {F : Row A s} (hB : 0 ≤ B) (h : Cost p k a B F) :
    ‖center D hN hs F‖ ≤ B*(1+N)^a*Sensor.weight D hN := by
  rw [center_apply,Sensor.weight,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ((h.bound _ hs (Sensor.point x)).trans ?_) (norm_nonneg _)
  exact mul_le_of_le_one_right (by positivity)
    (normAt_bound _ _ zero_le_one fun y => by
      rw [Sensor.point]
      split <;> simp)

structure Rate (s n o k a : ℕ) (d γ C P : ℝ) : Prop where
  pass : ∀ {G : ℕ → Row A s} {B : ℝ}, 0 ≤ B →
    (∀ j < n, Cost (q j) k a (B*discount γ (j-o)) (G j)) →
    ∀ j ≤ n, Cost (q j) (2*k) (a+1) (C*B*discount γ (j-o))
      (backward (predict hc hκ hq s) G n j)
  pay : ∀ {Y : ∀ i, Hilbert (q i)} {R : ℝ}, 0 < R →
    (∀ j ≤ n, Source.Bound (q j) 2 d (R*discount γ (j-o)) (Y j)) →
    ∀ j < n, Cost (q j) k a (P*R*discount γ (j-o)) (feedback hc hκ hq s Y j)

theorem rate {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ γ₀ > (0:ℝ), ∀ a : ℕ, 4 ≤ a →
    ∀ γ ∈ Set.Ioo (0:ℝ) γ₀, ∀ r : ℕ, ∀ d > (0:ℝ), ∃ C > (0:ℝ), ∃ P > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {s n : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ i, Lower (q i) κ),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η →
      (∀ j < n, Temporal.Realized ν hc (q j) ε L₀ (n-j)) →
      (∀ j < n, K.push (q j) = q (j+1)) → (∀ j, Homogeneous (q j)) →
      n ≤ s → 4 ≤ s → exp n ≤ 1+(s:ℝ) → ∀ o, Rate hc hκ hq s n o k a d γ C P := by
  obtain ⟨η₁,hη₁,L₁,hpass⟩ := weighted hν
  obtain ⟨η₂,hη₂,L₂,hpay⟩ := feedback_cost hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,max L₁ L₂,fun k hk => ?_⟩
  obtain ⟨γ₀,hγ₀,hpass⟩ := hpass k hk
  refine ⟨γ₀,hγ₀,fun a ha γ hγ r d hd => ?_⟩
  obtain ⟨C,hC,hpass⟩ := hpass a γ hγ
  obtain ⟨P,hP,hpay⟩ := hpay r d hd
  refine ⟨C,hC,P,hP,?_⟩
  intro A _ _ _ _ s n K q κ ε hK hκ hq ho hr hε hreal hstep hh hn hs he o
  have h₁ (L₀ : ℕ) (hL : L₀ ≤ max L₁ L₂) (j) (hj : j < n) :
      Temporal.Realized ν hK (q j) ε L₀ (n-j) := by
    obtain ⟨⟨L,hL',M,hM⟩,ht⟩ := hreal j hj
    exact ⟨⟨L,hL.trans hL',M,hM⟩,ht⟩
  refine ⟨hpass hK hκ hq ho hr (hε.trans (min_le_left _ _)) (h₁ L₁ (le_max_left _ _)) hstep hn hs he,
    fun {Y R} hR hY j hj => ?_⟩
  rw [mul_assoc P]
  have hpos := mul_pos hR (discount_pos γ ((j:ℤ)-o))
  have h₂ := hpay hK hκ hq ho hr (hε.trans (min_le_right _ _)) hj
    (h₁ L₂ (le_max_right _ _) j hj) (hstep j hj) (hh j) hs (Y := Y) hpos (hY j hj.le)
  exact h₂.mono (mul_pos hP hpos).le hk ha le_rfl

variable {hc hκ hq} {G : ℕ → Row A s}

theorem Rate.offset_bound (h : Rate hc hκ hq s (2*o) o k a d γ C P) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hG : ∀ j < 2*o, Cost (q j) k a (B*discount γ (j-o)) (G j)) :
    ‖offset hc hκ hq D hN hs o o G‖ ≤ C*B*(1+N)^(a+1)*Sensor.weight D hN := by
  have h₁ := h.pass hB hG o (by omega)
  rw [sub_self,discount,Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one] at h₁
  rw [offset,← two_mul]
  exact center_bound D hN hs (mul_nonneg hC hB) h₁

theorem Rate.cost {n : ℕ} (h : Rate hc hκ hq s n o k a d γ C P) (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hG : ∀ j < n, Cost (q j) k a (B*discount γ (j-o)) (G j))
    {Y : ∀ i, Hilbert (q i)} {R : ℝ} (hR : 0 < R)
    (hY : ∀ j ≤ n, Source.Bound (q j) 2 d (R*discount γ (j-o)) (Y j)) :
    ∀ j ≤ n, Cost (q j) (2*k) (a+1) (C*(P*R+B)*discount γ (j-o)) (law hc hκ hq s n Y G j) := by
  refine h.pass (by positivity) (fun j hj => ?_)
  rw [Pi.add_apply,add_mul]
  exact (h.pay hR hY j hj).add (hG j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
