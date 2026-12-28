module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Retain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock.Input

/-! Assemble both clock bounds on one periodic graph. The outer
length and the separation exponent are chosen before the charge
of a selected family and before the size of the damaged set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay

open Filter NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Twist.Row (Fresh ball ball_mono)
open Twist.Row.Region (graph place position place_mem)
open Twist.Row.Region.Clock (Envelope)
open Twist.Row.Jump (factor factor_ge)
open Scaling.Thermal.Length.Source (table)
open Scaling.Thermal.Length.Weak (target)
open Scaling.Thermal.Length.Weak.Lower (allowance_pos)

variable {p C₀ : ℝ}

theorem envelope (hp : 1 < p) (hp' : p < 2) (hC : 1 ≤ C₀)
    (hv : Volume.Growth p C₀) (hw : ∀ B, Weak.Bound ((p-1)/2) C₀ B) :
    Envelope p C₀ := by
  have hC' := zero_lt_one.trans_le hC
  obtain ⟨M,hM,hm⟩ := unit_lower hp hp' hC'
  obtain ⟨B,L₀,hB,hL₀,hv⟩ := hv
  obtain ⟨D,K₁,hD,_,hw⟩ := hw B
  refine ⟨B,L₀,hB,by omega,?_⟩
  intro l hl L hL c hc
  have hl' := (max_le_iff.mp hl).1
  let U := max D (343 * factor L)
  have hu : 1 ≤ U := le_trans (by linarith only [factor_ge L]) (le_max_right ..)
  obtain ⟨V,hV,K₂,_,hv⟩ := hv l (max_le_iff.mp hl).2 U hu
  let C := max ((Scaling.Thermal.Length.Weak.Lower.allowance c)⁻¹ + D) (1+M+2*V)
  have hCp : 0 < C := lt_of_lt_of_le (by positivity : 0 < 1+M+2*V) (le_max_right ..)
  refine ⟨C,hCp,max 7 (max K₁ K₂),le_max_left ..,?_⟩
  intro i j k hij hjk hk hs hr hi hj hk'
  obtain ⟨h₇,hk⟩ := max_le_iff.mp hk
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  have ht : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hs' : 7 * (2:ℕ)^j ≤ 2^k := by
    exact_mod_cast (le_div_iff₀ (by positivity : 0 < (2:ℝ)^j)).mp h₇
  have ht' : K₁ ≤ ((↑((2:ℕ)^k)):ℝ) / (↑((2:ℕ)^j):ℝ) := by simpa using hk₁

  filter_upwards [hv i j k hij hjk hk₂ hs hr hi hj hk',
    hw (2^k) j ht' (reduced hp hC' ht hj),
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(3*2^k)))]
    with P hV' hW hP o S hS q hq y hy h hh u hu₀ hu₁ f hf hf' Q W Y hcap
  have hsub := ball_mono o (Nat.mul_le_mul_right (2^k) hl')
  have hq' : Fresh (ball (4*2^k) o) q :=
    ⟨hq.1,hq.2.1,fun z hz => hq.2.2 z (hsub hz)⟩
  obtain ⟨E,hE,hcard,hwin⟩ :=
    hW o S (hS.mono_right hsub) q hq' y h hh u hu₀ hu₁ f hf hf' hcap
  have hQ : 0 ≤ Q := Scaling.Thermal.Length.Source.table_nonneg hq.1 hu₀.le
  have he : Volume.Estimate V U B (2^k) (2^j) o (Q ∘ some) y := hV' o q hq y hy
  have hU : (E.card:ℝ) ≤ ((↑((2:ℕ)^k)):ℝ)^3 * U /
      (((↑((2:ℕ)^k)):ℝ) / (↑((2:ℕ)^j):ℝ))^B := by
    rw [mul_comm]
    exact hcard.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show D ≤ U from le_max_left ..) (by positivity)) (by positivity))
  refine ⟨E,hE,?_,?_⟩
  · exact retain (graph P) S hh (place o) y hQ ht (by omega) hc
      (T := target (position o) 0 (2^k)) (fun h => h) hf.le
      (fun _ hi => hcap _ (place_mem hP o hi)) hD.le (le_max_left ..) hwin
  intro n hn hn'
  let d := Twist.Row.Jump.observed (graph P) S hh (place o) Q (2^k)
  have hd : Continuous d := Scaling.Thermal.Length.Weak.Loss.damage_continuous ..
  have hd' : Antitone d := Scaling.Thermal.Length.Weak.Loss.damage_anti ..
  exact upper (S := S) (hh := hh) hQ (Weak.table_le hq.2.1 hu₁) ht hs' hn hL hn'
    hP (le_max_right ..) he hV.le (hm j hj) (le_max_right ..) hE hU hd.measurable hd'
    (Twist.Row.Jump.threshold betaChi c (2^k) (2^j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Stay
end
