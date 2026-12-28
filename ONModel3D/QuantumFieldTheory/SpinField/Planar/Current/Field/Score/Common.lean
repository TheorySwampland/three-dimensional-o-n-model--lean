module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Pair.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Cumulant

@[expose] public section

/-! The first two moments of the number of common field-end
connections. All end labels in the two matchings are shared. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open MeasureTheory StatisticalMechanics PhaseDiagram XY
open XY.Current (integerCharge)
open Susceptibility.Average (Rotor)
open Pair Pair.Tape
open scoped Classical BigOperators

set_option synthInstance.maxSize 1024

variable {V E : Type} {R : Rotor V E} {n : E ⊕ V → ℕ}
  (b : V → Bool) (P : Stitch (At R n))

def emptyEq (e : Marks (At R n) P 0) : (pin b e).Solution ≃ Orientation P := by
  have he (h : Half n) : (pin b e).mark h = none := by
    rcases hc : (pin b e).mark h with _|c
    · rfl
    obtain ⟨i,_⟩ := flag_some b e hc
    exact Fin.elim0 i.2
  exact ⟨fun s => ⟨s.val,s.property.1,fun h hn => s.property.2.1 h hn (he h)⟩,
    fun s => ⟨s.val,s.property.1,fun h hn _ => s.property.2 h hn,fun h c hc =>
      by rw [he h] at hc; contradiction⟩,fun _ => rfl,fun _ => rfl⟩

variable [Fintype V] [Fintype E] [DecidableEq V]

theorem weighted_empty (f : Directions n → ℝ) :
    weighted 0 b P f = 𝔼 s : Orientation P, f s.val := by
  have he (e : Marks (At R n) P 0) :
      (𝔼 s : (pin b e).Solution, f s.val) = 𝔼 s : Orientation P, f s.val :=
    Fintype.expect_equiv (emptyEq b P e) _ _ (fun _ => rfl)
  simp only [weighted,he,← Finset.sum_mul,← ratio_sum,ratio_zero,one_mul]

def fields (ω : Draw R) : ℝ := Fintype.card (End ω.1)

def shared (ω : Draw R) := common ω.2.1 ω.2.2

def up (_ : V) := true

theorem vacuum_readout (F : Observable) (ω : Draw R) :
    readout 0 0 up up F ω =
      𝔼 u : Orientation ω.2.2, 𝔼 s : Orientation ω.2.1,
        F (fields ω) (score ω.2.1 ω.2.2 s u) := by
  simp only [readout,paired,weighted_empty]
  exact Finset.expect_comm ..

theorem first_readout (ω : Draw R) :
    readout 0 0 up up (fun M _ => M) ω = fields ω := by
  let := orientation_nonempty ω.2.1
  let := orientation_nonempty ω.2.2
  simp only [vacuum_readout,Fintype.expect_const]

theorem second_readout (ω : Draw R) : readout 0 0 up up second ω = shared ω := by
  let := orientation_nonempty ω.2.1
  let := orientation_nonempty ω.2.2
  rw [vacuum_readout]
  simp only [second,div_eq_mul_inv,← Finset.expect_mul,Finset.expect_sub_distrib,
    Fintype.expect_const,mean_second]
  unfold fields shared
  ring

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem zero_sum : (0:V → ℤ)+0 = fun x => source 0 (up x) := by
  funext x
  simp [source]

omit [Fintype V] [Fintype E] [DecidableEq V] in
private theorem zero_diff : (0:V → ℤ)-0 = fun x => source 0 (up x) := by
  funext x
  simp [source]

private theorem zero_probe (R : Rotor V E) (F : Observable) {C : ℝ}
    (hs : HasSum (fun u => base R 1 1 u * F (red u + blue u) (red u - blue u)) C) :
    Integrable (readout 0 0 up up F) (law R) ∧ (∫ ω, readout 0 0 up up F ω ∂law R) = C := by
  refine readout_integral 0 0 (k := 0) (l := 0) (b := up) (c := up) zero_sum zero_diff F ?_
  unfold signal
  simpa only [show integerCharge (0 : V → ℤ) = 1 by simp [integerCharge]] using hs

theorem fields_mean (R : Rotor V E) :
    Integrable fields (law R) ∧ (∫ ω, fields ω ∂law R) = firstValue R 1 1 := by
  simpa only [show readout (R := R) 0 0 up up (fun M _ => M) = fields
    from funext first_readout] using zero_probe R (fun M _ => M) (first_sum R 1 1)

theorem shared_mean (R : Rotor V E) :
    Integrable shared (law R) ∧ (∫ ω, shared ω ∂law R) = secondValue R 1 1 := by
  simpa only [show readout (R := R) 0 0 up up second = shared
    from funext second_readout] using zero_probe R second (second_sum R 1 1)

set_option maxHeartbeats 700000 in
theorem shared_second (R : Rotor V E) :
    Integrable (fun ω => shared ω ^ 2) (law R) ∧
    12 * (∫ ω, shared ω ^ 2 ∂law R) ≤ fourthValue R 1 1 := by
  obtain ⟨i,h⟩ := zero_probe R fourth (fourth_sum R 1 1)
  have hb (ω : Draw R) : 12 * shared ω ^ 2 ≤ readout 0 0 up up fourth ω := by
    rw [vacuum_readout]
    exact common_bound ω.2.1 ω.2.2
  have i' : Integrable (fun ω => shared ω ^ 2) (law R) := by
    refine i.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    linarith only [hb ω,sq_nonneg (shared ω)]
  refine ⟨i',?_⟩
  rw [← h,← integral_const_mul]
  exact integral_mono (i'.const_mul _) i hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end

/-! Uniform periodic bound for the variance of the number of
shared end pairs. The cumulant estimate applies directly to the
sum of the longitudinal spin coordinates. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score

open MeasureTheory StatisticalMechanics PhaseDiagram XY
open Susceptibility.Average (Rotor)
open LeeYang (mean)
open LayerBridge.Capacity (mean_const_mul)
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level tilt mean_total continuous_tilt)
open Critical.Activation (total continuous_total)
open NonGaussian (betaChi)
open Pair.Tape (Draw law)

variable {V E : Type} [Fintype V] [Fintype E]

theorem power_zero (R : Rotor V E) (p : Charge V) : readPower R p 0 = R.read p := by
  simp only [readPower,pow_zero,mul_one,Rotor.read_spin]

theorem power_one (R : Rotor V E) : readPower R 1 0 = 1 := by
  rw [power_zero,Rotor.read,XY.fourier_one]

variable (L : Side) {h : ℝ} (hh : 0 ≤ h)

theorem probe :
    (rotor L hh).probe = fun σ => h * total 0 σ := by
  funext σ
  change (∑ x : Cube L, h * (σ x).val 0) = _
  rw [← Finset.mul_sum]
  rfl

theorem unmarked (k : ℕ) :
    readPower (rotor L hh) 1 k = h ^ k *
      mean (tilt (N := 2) betaChi (project L) 0 h) (fun σ => total 0 σ ^ k) := by
  simp only [readPower,rotor_spin,probe,show ∀ σ, re ((1 : Charge (Cube L))
    (points (Cube L) σ)) = 1 from fun _ => rfl,one_mul,mul_pow,mean_const_mul]

theorem first_field :
    firstValue (rotor L hh) 1 1 =
      2 * h * (Fintype.card (Cube L) * level (N := 2) betaChi (project L) 0 h) := by
  simp only [firstValue,power_one,mul_one,one_mul,unmarked,pow_one,mean_total]
  ring

theorem mean_center :
    secondValue (rotor L hh) 1 1 = h ^ 2 *
      mean (tilt (N := 2) betaChi (project L) 0 h)
        (fun σ => (total 0 σ - mean (tilt (N := 2) betaChi (project L) 0 h) (total 0)) ^ 2) := by
  rw [Twist.Cumulant.variance (continuous_tilt ..) (continuous_total ..)]
  simp only [secondValue,two,power_one,mul_one,one_mul,unmarked,pow_one]
  ring

theorem fourth_center :
    let K := tilt (N := 2) betaChi (project L) 0 h
    let X := total (N := 2) (T := Cube L) 0
    let u := mean K X
    let v := mean K (fun σ => (X σ - u) ^ 2)
    let w := mean K (fun σ => (X σ - u) ^ 4)
    fourthValue (rotor L hh) 1 1 - 12 * secondValue (rotor L hh) 1 1 ^ 2 =
      2 * h ^ 4 * (w - 3 * v ^ 2) + 12 * h * u := by
  dsimp only
  rw [Twist.Cumulant.centered (continuous_tilt ..) (continuous_total ..)]
  simp only [fourthValue,secondValue,two,firstValue,power_one,mul_one,one_mul,unmarked,pow_one]
  ring

theorem centered_shared (R : Rotor V E) [DecidableEq V] :
    Integrable (fun ω => (shared ω - secondValue R 1 1)^2) (law R) ∧
      12 * (∫ ω, (shared ω - secondValue R 1 1)^2 ∂law R) ≤
        fourthValue R 1 1 - 12 * secondValue R 1 1 ^ 2 := by
  let m := secondValue R 1 1
  obtain ⟨i₁,h₁⟩ := shared_mean R
  obtain ⟨i₂,h₂⟩ := shared_second R
  have he (ω : Draw R) :
      (shared ω - secondValue R 1 1)^2 = shared ω^2 - (2*m)*shared ω + m^2 := by
    unfold m
    ring
  simp only [he]
  have h₃ := i₁.const_mul (2*m)
  have h₄ : Integrable (fun _ => m^2) (law R) := integrable_const _
  refine ⟨(i₂.sub h₃).add h₄,?_⟩
  have idiff : Integrable (fun ω => shared ω ^ 2 - (2*m)*shared ω) (law R) := i₂.sub h₃
  rw [integral_add idiff h₄,integral_sub i₂ h₃,integral_const_mul,h₁,
    integral_const,probReal_univ,one_smul]
  unfold m
  linarith only [h₂]

theorem variance (hh : 0 < h) :
    let R := rotor L hh.le
    (∫ ω, (shared ω - secondValue R 1 1)^2 ∂law R) ≤
      3 * h * (Fintype.card (Cube L) * level (N := 2) betaChi (project L) 0 h) := by
  intro R
  have ht := (centered_shared R).2
  have hn : 0 ≤ secondValue R 1 1 := by
    rw [← (shared_mean R).2]
    exact integral_nonneg (fun _ => common_nonneg _ _)
  have hc := Twist.Cumulant.periodic L hh
  rw [show R = rotor L hh.le from rfl, fourth_center] at ht
  rw [show R = rotor L hh.le from rfl, mean_center] at hn
  rw [← mean_total]
  dsimp only at ht hc
  linarith only [ht,hc,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score
end
