module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single prediction through any number of steps is admissible
against every row with a fixed polynomial cost. -/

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
open NonGaussian Real

private theorem charge_bound {d c ω B C D F : ℝ} {M N s i : ℕ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D) (hF : 0 ≤ F)
    (hd : 0 < d) (hc : 2*d ≤ c) (hω : 2*d ≤ ω) (a : ℕ) (hi : i ≤ M) (hM : M ≤ 2*N+i+4) :
    B*(1+M)^a*(C*(1+N)*exp (-(ω*i))*F) +
      ∑ j ∈ Ico M s, B*(1+((j+1:ℕ):ℝ))^a*(D*exp (-(c*j))*F) ≤
    (C*5^a*mass a d+D*2^a*mass a d)*B*(1+N)^(a+1)*exp (-(d*i))*F := by
  have h₁ := first_price hd hω a hM
  have h₂ := later_price (s := s) hd hc a hi
  have h₃ : ∑ j ∈ Ico M s, B*(1+((j+1:ℕ):ℝ))^a*(D*exp (-(c*j))*F) =
      B*D*F*∑ j ∈ Ico M s, (1+((j+1:ℕ):ℝ))^a*exp (-(c*j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h₄ := mass_nonneg a d
  refine le_trans ?_ (le_of_eq (show B*C*F*(5^a*mass a d*(1+N)^(a+1)*exp (-(d*i))) +
      B*D*F*(2^a*mass a d*exp (-(d*i))*(1+N)^(a+1)) = _ by ring))
  rw [h₃]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (h₂.trans
    (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))))) (by positivity))
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ B*C*F))

theorem charge {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ d > (0:ℝ), ∀ a : ℕ, ∃ P > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t i : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
      (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → i ≤ s → 4 ≤ s → exp i ≤ 1+(s:ℝ) →
      ∀ {B : ℝ} {G : Row A s}, 0 ≤ B → Cost (q i) k a B G → ∀ f : Test A N,
      |G (Spatial.clipped hc hκ hq h f i)| ≤
        P*B*(1+N)^(a+1)*exp (-(d*i))*normAt (q 0) (2*k) f := by
  obtain ⟨η₁,hη₁,L₀,ht⟩ := time hν
  obtain ⟨η₂,hη₂,hs⟩ := space hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,L₀,fun k hk => ?_⟩
  obtain ⟨C,hC,ω,hω,ht⟩ := ht k hk
  obtain ⟨D,hD,c,hc,hs⟩ := hs k hk
  let d := min 1 (min (ω/2) (c/2))
  have hd : 0 < d := lt_min one_pos (lt_min (half_pos hω) (half_pos hc))
  have hdω : 2*d ≤ ω := by
    linarith only [show d ≤ ω/2 from (min_le_right _ _).trans (min_le_left _ _)]
  have hdc : 2*d ≤ c := by
    linarith only [show d ≤ c/2 from (min_le_right _ _).trans (min_le_right _ _)]
  refine ⟨d,hd,fun a => ?_⟩
  let P := C*5^a*mass a d+D*2^a*mass a d
  have hp₀ := mass_nonneg a d
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨P+2^(a+1),by positivity,?_⟩
  intro A _ _ _ _ r N s t i K q κ ε hK hκ hq h ho hr hε hreal hstep hi his h4 he B G hB hG f
  have hF := normAt_nonneg (q 0) (2*k) f
  rcases le_or_gt (2*N) s with hN|hN
  · let M := max (2*N) (max i 4)
    have hn : N ≤ M := by unfold M; omega
    have hm : 2*N ≤ M := le_max_left _ _
    have hmi : i ≤ M := by unfold M; omega
    have hm₀ : 4 ≤ M := by unfold M; omega
    have hms : M ≤ s := by unfold M; omega
    have h₁ := ht hK hκ hq hn ho hr (hε.trans (min_le_left _ _)) hreal hstep hi hm hmi hm₀ f
    have h₂ (j) (hj : M ≤ j) (_ : j < s) :=
      hs hK hκ hq (hn.trans hj) (hε.trans (min_le_right _ _)) hreal hstep hi (hm.trans hj)
        (hmi.trans hj) (hm₀.trans hj) f
    refine (hG.telescope hK hκ hq h hn hms f i hB h₁ h₂).trans ?_
    refine (charge_bound hB hC.le hD.le hF hd hdc hdω a hmi
      (by unfold M; omega : M ≤ 2*N+i+4)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hB) (by positivity))
      (by positivity)) hF
  · have h₁ := clipped_contract hK hκ hq (k := k) (by omega)
      (fun j hj => hstep j (hj.trans_le hi)) h f
    have h₂ := hG.bound s le_rfl (Spatial.clipped hK hκ hq h f i)
    rw [lift_self] at h₂
    refine h₂.trans (mul_le_mul ?_ (h₁.trans (normAt_mono _ (by omega) _)) (normAt_nonneg _ _ _)
      (by positivity))
    refine (mul_le_mul_of_nonneg_left (wide_price (min_le_left 1 (min (ω/2) (c/2))) he hN a)
      hB).trans ?_
    calc
      _ = 2^(a+1)*B*(1+N)^(a+1)*exp (-(d*i)) := by unfold d; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hP) hB) (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
