module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Modulo
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translation differences in each potential have a negligible
response. A small additional layer budget costs linearly. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Filter Finset MeasureTheory NonGaussian Reference
open Selection.Meet.Reading (record positive project)
open Selection.Meet.Clipping (direct)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (vector_apply point point_moment)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming vector → detectorVector
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor renaming weight → detectorWeight
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (Interval)
open Real (log exp)
open scoped Classical

universe u

theorem interval_lower {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L L₀ t j a m : ℕ} {K : Channel (width m) A} {p q : ℕ → Letters A} {κ ε d : ℝ}
    {hc : Meet.Mixing.Interior K} (I : Interval ν hc κ ε L₀ t j a d p q) (hL : L ≤ L₀) :
    Interval ν hc κ ε L t j a d p q := by
  obtain ⟨⟨L',hL',P⟩,hv⟩ := I.initial
  exact ⟨I.left,I.right,I.step,I.small,⟨⟨L',hL.trans hL',P⟩,hv⟩,I.visits⟩

theorem detector_modulo {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ d₀ > (0:ℝ),
    ∀ r N a₀ : ℕ, ∀ C₀ > (0:ℝ), ∃ C > (0:ℝ), ∃ H₀ ≥ (1:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] {t j a s : ℕ}
      {K : Channel (width r) A} {p q : ℕ → Letters A} {κ ε d y S : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ t j a d p q)
      (D : Detector A X) (hN : D.sites ⊆ box N) (h : N ≤ s),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → 0 < y → y ≤ 1 → (t:ℝ) ≤ C₀*(1-log y) →
      H₀*(1+(N:ℝ)+(1-log y)) ≤ s → 0 ≤ S → ∀ (hQ : ∀ i, Homogeneous (q i))
        (V U W : ℕ → ∀ l, Word A l → ℝ),
      (∀ i < t, Decays (q i) (2*k) d₀ (y^(-(a₀:ℝ))) (V i) ∧
        Decays (q i) (2*k) d₀ (y^(-(a₀:ℝ))) (U i+W i) ∧
        Modulo (hQ i) k 27 d₀ (y^(-(a₀:ℝ))) (V i) (U i+W i) ∧
        Decays (q i) (2*k) d₀ S (W i)) →
      ‖(∑ i ∈ range t, detectorVector hc hκ I.right h D hN i (V i)) -
        ∑ i ∈ range t, detectorVector hc hκ I.right h D hN i (U i)‖ ≤
        C*(S+y^2)*detectorWeight D hN := by
  obtain ⟨η₁,hη₁,L₁,hE⟩ := Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.estimate hν
  obtain ⟨η₂,hη₂,L₂,hM⟩ := modulo hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,max L₁ L₂,?_⟩
  intro k hk d₀ hd₀ r N a₀ C₀ hC₀
  obtain ⟨ω,hω,hE⟩ := hE k hk
  obtain ⟨C₁,hC₁,hE⟩ := hE r d₀ hd₀
  obtain ⟨C₂,hC₂,ω₂,hω₂,hM⟩ := hM k hk d₀ hd₀ r 27
  obtain ⟨C₃,hC₃,H₁,hH₁,hcost⟩ := tail_cost hω₂ hC₀ 0 a₀
  let G := (1-exp (-ω))⁻¹
  have hρ : exp (-ω) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hω)
  have hG : 0 < G := inv_pos.mpr (sub_pos.mpr hρ)
  let P := C₁*(1+(N:ℝ))^4
  have hP : 0 < P := by unfold P; positivity
  refine ⟨P*G+C₂*C₃,by positivity,max H₁ (max 80 (2*C₀)),hH₁.trans (le_max_left _ _),?_⟩
  intro A _ _ _ _ X _ _ t j a s K p q κ ε d y S hc hκ I D hN h ho hr hε hy hy' ht hs hS hQ V U W hrep
  have hl : 0 ≤ -log y := neg_nonneg.mpr (Real.log_nonpos hy.le hy')
  have hN₁ : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hbase : 0 ≤ 1+(N:ℝ)+(1-log y) := by linarith only [hl,hN₁]
  have hs₁ : 80*(1+(N:ℝ)+(1-log y)) ≤ s := (mul_le_mul_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) hbase).trans hs
  have hs₂ : 2*C₀*(1+(N:ℝ)+(1-log y)) ≤ s := (mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) hbase).trans hs
  have hs₃ : H₁*(1-log y) ≤ s := by
    refine (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hH₁)).trans
      ((mul_le_mul_of_nonneg_right (le_max_left _ _) hbase).trans hs)
    linarith only [hN₁]
  have h16 : 16*N ≤ s := by
    have : (16*N:ℝ) ≤ s := by linarith only [hs₁,hl,hN₁]
    exact_mod_cast this
  have h80 : 80 ≤ s := by
    have : (80:ℝ) ≤ s := by linarith only [hs₁,hl,hN₁]
    exact_mod_cast this
  have h2t : 2*t ≤ s := by
    have h₀ := mul_le_mul_of_nonneg_left (show 1-log y ≤ 1+(N:ℝ)+(1-log y) by linarith only [hN₁])
      hC₀.le
    have : (2*t:ℝ) ≤ s := by linarith only [ht,h₀,hs₂]
    exact_mod_cast this
  let e := C₂*(1+(s:ℝ))^3*exp (-(ω₂*s))*(1+1)*y^(-(a₀:ℝ))
  let Z := detectorVector hc hκ I.right h D hN
  let w := detectorWeight D hN
  have hw : 0 ≤ w := Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.weight_nonneg D hN
  have hstep (i) (hi : i ∈ range t) : ‖Z i (V i) - Z i (U i)‖ ≤
      (P*S*exp (-ω)^i + e)*w := by
    have hit := mem_range.mp hi
    obtain ⟨hv,hu,hmod,hW⟩ := hrep i hit
    have h₁ : ‖Z i (V i) - Z i (U i + W i)‖ ≤ e*w := by
      unfold Z w
      rw [vector_apply,vector_apply,← sum_sub_distrib,detectorWeight,mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
      rw [← sub_smul,norm_smul,Real.norm_eq_abs]
      have hb (z) : |point x z| ≤ 1 := by unfold point; split_ifs <;> simp
      exact mul_le_mul_of_nonneg_right
        (hM hc hκ (interval_lower I (le_max_right _ _)) h (point x) ho hr
          (hε.trans (min_le_right _ _)) hit h16 (by omega) h80
          (point_moment (p 0) (q 0) hk x) zero_le_one hb (by positivity) (hQ i) hv hu hmod)
        (norm_nonneg _)
    have h₂ : ‖Z i (W i)‖ ≤ P*S*exp (-ω)^i*w := by
      refine (hE.vector_bound D hN hc hκ (interval_lower I (le_max_left _ _)) h ho hr
        (hε.trans (min_le_left _ _)) hit (by omega) (by omega) (by omega) (hQ i) hW).trans_eq ?_
      unfold P w
      rw [← Real.exp_natCast_mul,show (i:ℝ)* -ω = -(ω*i) by ring]
      ring
    have he : Z i (V i)-Z i (U i) = Z i (W i)+(Z i (V i)-Z i (U i+W i)) := by
      rw [map_add]
      abel
    rw [he,add_mul]
    exact (norm_add_le _ _).trans (add_le_add h₂ h₁)
  have hgeom : ∑ i ∈ range t, exp (-ω)^i ≤ G :=
    ((summable_geometric_of_lt_one (Real.exp_pos _).le hρ).sum_le_tsum _
      fun _ _ => by positivity).trans_eq (tsum_geometric_of_lt_one (Real.exp_pos _).le hρ)
  have hpay : t*e ≤ C₂*C₃*y^2 := by
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left
      (hcost hy hy' s (Nat.cast_nonneg t) ht hs₃) hC₂.le).trans_eq (mul_assoc _ _ _).symm)
    unfold e
    rw [Nat.cast_zero,neg_zero,Real.rpow_zero]
    ring
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum hstep).trans ?_)
  rw [← sum_mul,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hw
  refine (add_le_add (mul_le_mul_of_nonneg_left hgeom (by positivity)) hpay).trans ?_
  have h₁ : 0 ≤ P*G*y^2 := by positivity
  have h₂ : 0 ≤ C₂*C₃*S := by positivity
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
end
