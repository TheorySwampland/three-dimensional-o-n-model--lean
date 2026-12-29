module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Mean.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Second
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The untruncated magnetic response, density approximation and
projected losses on a single thermal row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Mean

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (leg)
open Relay
open scoped Real

theorem approximation (ht : Current.BoundedTwist) (k : ℕ) (hk : Even k) (hk' : k ≠ 0) :
    ∃ (L : ℕ) (K Z : ℝ), 2 ≤ L ∧ 1 ≤ K ∧ 1 ≤ Z ∧
    ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → L*l ≤ d →
    (8:ℝ)*d*m b ≤ 1 →
    let ν := XY.freeState b
    let D := move o (box d)
    let C := move o (box l)
    let F := offset o l
    let n := 1 / leg ν l
    let v := signal b ν D C
    let a := alignedMean b D (reading F n)
    let E := error b ν D C v
    (leg ν d / leg ν l ≤ K*a) ∧
    (∀ σ i, |v σ i| ≤ 1) ∧
    (∀ σ i, |read b D F n σ i - a * v σ i| ≤ Z * √(E σ)) ∧
    (∀ A ⊆ C, ∀ σ, loss (base ν A) (channel b ν D A σ) (model b ν D A (v σ)) ≤ E σ) ∧
    (∫ σ, E σ ^ k ∂ν.toMeasure) ≤ (K * cost ν l d)^k := by
  obtain ⟨L₁,K₁,hL₁,hK₁,hmoment⟩ := Kernel.approximation ht k hk hk'
  obtain ⟨L₂,K₂,hL₂,_,hwires⟩ := Kernel.wires ht
  obtain ⟨A,hA,hsecond⟩ := Pilot.second ht
  obtain ⟨B,hB,hfull⟩ := Pilot.second_full ht
  obtain ⟨α,H,_,_,hH,hrow⟩ := Power.rows_of_current ht
  let K := max K₁ (64*H)
  let Z := √(2*A+3*B)
  have hZ : 1 ≤ Z := by
    rw [← Real.sqrt_one]
    change √1 ≤ √(2*A+3*B)
    exact Real.sqrt_le_sqrt (by linarith only [hA,hB])
  refine ⟨max L₁ L₂,K,Z,hL₁.trans (le_max_left ..),hK₁.trans (le_max_left ..),hZ,?_⟩
  intro b o l d hl hld hm ν D C F n v a E
  have hd₁ := (Nat.mul_le_mul_right l (le_max_left L₁ L₂)).trans hld
  have hd₂ := (Nat.mul_le_mul_right l (le_max_right L₁ L₂)).trans hld
  have hld' : 2*l ≤ d := (Nat.mul_le_mul_right l hL₁).trans hd₁
  have hle : l ≤ d := by omega
  have hd : 1 ≤ d := hl.trans hle
  have hb := Length.in_band b.property
  have hm₀ := Thermal.m_nonneg hb
  have ht' : (d:ℝ)*m b ≤ 1 := by linarith only [hm]
  have hl' : (l:ℝ)*m b ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hm₀).trans ht'
  have hh := hrow b b.property (8*d) (by simpa using hm)
  have hν := XY.freeState_free hb.1.le
  have hC : C ⊆ D := cube_inside o hle
  have hF : F ⊆ C := offset_subset o l
  have hregion := inRegion_of_gibbs (free_isGibbs hν) D
  obtain ⟨hw,hs,hv⟩ := hwires b o l d hl hd₂ hm
  have hw' (x : Pattern 2 C) (i : Fin 2) : |wire b ν D C x i| ≤ 1/16 :=
    (hw x i).trans hs
  have hq (σ : SpinConfiguration 2) (x : Pattern 2 C) :
      0 ≤ model b ν D C (v σ) x ∧ model b ν D C (v σ) x ≤ 3/2 := by
    have h := abs_le.mp (model_bound hw' (hv σ) x)
    constructor <;> linarith only [h.1, h.2]
  have hn : 0 < leg ν l := Probe.leg_pos hh.free l
  have ha₀ : n * (leg ν (8*d) / 2) ≤ a :=
    Probe.aligned_lower b o hd (hF.trans hC) (offset_nonempty o l) (div_nonneg zero_le_one hn.le)
  have ha : 0 ≤ a := (mul_nonneg (div_nonneg zero_le_one hn.le)
    (div_nonneg (Probe.leg_pos hh.free (8*d)).le (by norm_num))).trans ha₀
  have hcoeff : leg ν d / leg ν l ≤ K*a := calc
    _ ≤ (32*H*leg ν (8*d)) / leg ν l :=
      div_le_div_of_nonneg_right (Probe.eight_leg hh hd le_rfl) hn.le
    _ = 64*H * (n * (leg ν (8*d) / 2)) := by unfold n; ring
    _ ≤ 64*H*a := mul_le_mul_of_nonneg_left ha₀ (by positivity)
    _ ≤ K*a := mul_le_mul_of_nonneg_right (le_max_right ..) ha
  refine ⟨hcoeff,hv,fun σ i => transfer hν (hregion C hC).window hC hF n v σ i
    (hsecond b o l d hl hld' ht' σ) (hfull b o l hl hl') (hq σ),?_ ,?_⟩
  · intro S hS σ
    have hwS := wire_bound hregion hS hC hw'
    exact window_loss hregion hS hC σ
      (model_pos hwS (hv σ) (by norm_num)) (fun x => (hq σ x).1)
  · exact (hmoment b o l d hl hd₁ hm).trans (pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hK₁) (Kernel.cost_pos b l d).le)
      (mul_le_mul_of_nonneg_right (le_max_left ..) (Kernel.cost_pos b l d).le) k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Compare.Mean
