module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Twice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Returns
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Probe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Rare events outside stay rare, as a consequence of the signed exterior
estimate at every cluster law. Each sequence of radii has a subsequence
whose fields converge, and the indicator of the event is the test. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter StatisticalMechanics NonGaussian Critical Scaling
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction (freeCube prediction_le_integral)
open Scaling.Selection.Network.Eliminate (sampleMesh sampleMesh_val)
open Scaling.Selection.Network.Eliminate.Origin (Middle Signed Signed.exterior)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {R : Spacing}

/-- It suffices to find the intermediate wall along a subsequence, with a
radius and a bound chosen for that subsequence. -/
theorem sealed_of_subsequence (hν : IsFreeBoundaryState betaChi ν)
    (h : ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : Spacing) (Q : FieldLaw 2) (C : ℝ),
        0 ≤ C ∧ Middle ν S p Q R C ∧
        Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r (φ i)))) atTop (𝓝 Q)) :
    Sealed ν := by
  intro r hr
  obtain ⟨φ,hφ,R,Q,C,hC,hm,hl⟩ := h r hr
  have hrφ : Tendsto (fun i => r (φ i)) atTop atTop := hr.comp hφ.tendsto_atTop
  obtain ⟨N,b,hRb,hb,hN,hs⟩ := hm _ hrφ hl
  have hR : 0 < R.val := R.property
  let d := ⌈1/R.val⌉₊+1
  refine ⟨φ,hφ,d,Nat.le_add_left 1 _,fun X hX hX₀ hX₁ E hE hEd hE₀ => ?_⟩
  have hpos : ∀ᶠ i in atTop, 0 < r (φ i) := hrφ.eventually_gt_atTop 0
  have hNr : ∀ᶠ i in atTop, r (φ i) < N i ∧ N i ≤ d*r (φ i) := by
    filter_upwards [hpos,hN.eventually (lt_mem_nhds hRb),hN.eventually (gt_mem_nhds hb)] with i hi h₁ h₂
    rw [sampleMesh_val R hi] at h₁ h₂
    have hi' : (0:ℝ) < r (φ i) := Nat.cast_pos.mpr hi
    rw [div_mul_eq_mul_div,lt_div_iff₀ hi'] at h₁
    rw [div_mul_eq_mul_div,div_lt_iff₀ hi'] at h₂
    refine ⟨by exact_mod_cast lt_of_mul_lt_mul_left h₁ hR.le,?_⟩
    have h₃ : (N i:ℝ) ≤ 1/R.val * r (φ i) := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ hR]
      linarith only [h₂,hi']
    have h₄ : (1/R.val : ℝ) ≤ d := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    exact_mod_cast h₃.trans (mul_le_mul_of_nonneg_right h₄ hi'.le)
  let Y (i : ℕ) : Scaling.Selection.Network.Eliminate.Wall.Test (r (φ i)) := ⟨X i,(hX i).bounded,(hX i).reads⟩
  have hY := hs Y 1 zero_le_one (hpos.mono fun i hi => by
    have hx := (hX i).bounded
    have hint : Integrable (X i) (freeCube (r (φ i))).toMeasure := by
      obtain ⟨B,hB⟩ := hx.2
      exact Integrable.of_bound hx.1.aestronglyMeasurable B (.of_forall hB)
    refine (prediction_le_integral hi hx.1 hint).trans (le_of_eq_of_le (integral_congr_ae (.of_forall fun σ => ?_)) (hX₁ i))
    exact abs_of_nonneg (hX₀ i σ))
  have he₀ (i : ℕ) : 0 ≤ ∫ σ in E i, X i σ ∂ν.toMeasure := integral_nonneg fun σ => hX₀ i σ
  refine tendsto_order.mpr ⟨fun a ha => .of_forall fun i => ha.trans_le (he₀ i),fun a ha => ?_⟩
  have hx := hY.exterior hν (mul_nonneg hC zero_le_one) (hNr.mono fun i h => h.1) 1 (half_pos ha)
  have hq : Tendsto (fun i => C*1*Real.sqrt (ν.toMeasure.real (E i))) atTop (𝓝 0) := by
    have h₁ := ((Real.continuous_sqrt.tendsto 0).comp hE₀).const_mul (C*1)
    rwa [Real.sqrt_zero,mul_zero] at h₁
  filter_upwards [hx,hNr,hq.eventually (gt_mem_nhds (half_pos ha))] with i h₁ h₂ h₃
  let G : Ω → ℝ := (E i).indicator 1
  have hG (σ : Ω) : G σ = 1 ∨ G σ = 0 := by
    by_cases hσ : σ ∈ E i
    · exact .inl (Set.indicator_of_mem hσ _)
    · exact .inr (Set.indicator_of_notMem hσ _)
  have hG₁ (σ : Ω) : |G σ| ≤ 1 := by rcases hG σ with h | h <;> rw [h] <;> norm_num
  have g := h₁ G ⟨measurable_one.indicator (hE i),1,hG₁⟩ hG₁ fun σ τ he => by
    have h := hEd i (x := σ) (y := τ) fun x hx => he x fun hx' => hx (Finset.mem_coe.mpr (Critical.Cut.box_subset h₂.2 (Finset.mem_coe.mp hx')))
    have h' : σ ∈ E i ↔ τ ∈ E i := Eq.to_iff h
    by_cases hσ : σ ∈ E i
    · rw [show G σ = 1 from Set.indicator_of_mem hσ _,show G τ = 1 from Set.indicator_of_mem (h'.mp hσ) _]
    · rw [show G σ = 0 from Set.indicator_of_notMem hσ _,show G τ = 0 from Set.indicator_of_notMem (mt h'.mpr hσ) _]
  have e₁ : (∫ σ, (Y i).val σ * G σ ∂ν.toMeasure) = ∫ σ in E i, X i σ ∂ν.toMeasure := by
    rw [← integral_indicator (hE i)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change X i σ * (E i).indicator 1 σ = (E i).indicator (X i) σ
    by_cases hσ : σ ∈ E i
    · rw [Set.indicator_of_mem hσ,Set.indicator_of_mem hσ,Pi.one_apply,mul_one]
    · rw [Set.indicator_of_notMem hσ,Set.indicator_of_notMem hσ,mul_zero]
  have e₂ : Scaling.Selection.Network.Eliminate.Origin.Cube.l2 ν.toMeasure G = Real.sqrt (ν.toMeasure.real (E i)) := by
    refine congrArg Real.sqrt ?_
    rw [← integral_indicator_one (hE i)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change G σ^2 = G σ
    rcases hG σ with h | h <;> rw [h] <;> norm_num
  rw [e₁,e₂] at g
  linarith only [(le_abs_self _).trans g,h₃]

theorem sealed_of_middle (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : ∀ Q ∈ clusterLaws ν S p, ∃ C : ℝ, 0 ≤ C ∧ Middle ν S p Q R C) : Sealed ν := by
  refine sealed_of_subsequence (S := S) (p := p) hν fun r hr => ?_
  have hv : Vanishing fun i => sampleMesh R (r i) := (Scaling.Selection.Network.Eliminate.vanishing R).comp hr
  obtain ⟨φ,Q,hφ,hl,_⟩ := probe_extract hν hS hp hv
  obtain ⟨C,hC,hm⟩ := h Q ⟨_,hv.subseq hφ,hl.1⟩
  exact ⟨φ,hφ,R,Q,C,hC,hm,hl.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
