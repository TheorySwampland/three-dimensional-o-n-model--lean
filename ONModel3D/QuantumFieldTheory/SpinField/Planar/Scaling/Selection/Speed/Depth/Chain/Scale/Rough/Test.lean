module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Coin.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Table
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Ring

/-! A polynomial bound for the change in the derivative of a
finite entrance test. The estimate is uniform in the test itself
and does not contain the number of words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open Observation (generator)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {d : Spacing} {x : ℝ}
open Recovery.Layer.Match Recovery.Letter
open UniqueCFT.Report (Law)
open Gain.Private (differential)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A]
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

private theorem price (M : ℕ) {U C : ℝ} (hU : 1 ≤ U) (hC : 1 ≤ C) :
    ((Fintype.card ↥(box M):ℝ) + (Fintype.card ↥(box M):ℝ)^2)*(U*(C*(width M:ℝ)^12)) ≤
      2*U*C*(width M:ℝ)^18 := by
  have he : (Fintype.card ↥(box M):ℝ) = (width M:ℝ)^3 := by
    rw [Fintype.card_coe,box_card,Nat.cast_pow]
    rfl
  have hw : 1 ≤ (width M:ℝ) := by exact_mod_cast (width_pos M : 1 ≤ width M)
  have h₂ := pow_le_pow_right₀ hw (show 3 ≤ 6 by decide)
  rw [he,← pow_mul]
  exact (mul_le_mul_of_nonneg_right (add_le_add h₂ le_rfl)
    (by positivity : 0 ≤ U*(C*(width M:ℝ)^12))).trans_eq (by ring)

theorem test_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (d : Spacing) (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ T : ℝ, ∀ {s u : ℝ}, T < s → T < u →
    ∀ {M : ℕ} (f : Word (A × Tag.Bits) M → ℝ), (∀ y, |f y| ≤ 1) →
      let P := fun t σ (i : ↥(box M)) => Flow.entrance ν S p d ψ b e freq t σ i.val
      let V := fun t σ (i : ↥(box M)) => Flow.rate ν S p d ψ b e freq t σ i.val
      |(∫ σ, differential (P s σ) (V s σ) f ∂ν.toMeasure) -
        (∫ σ, differential (P u σ) (V u σ) f ∂ν.toMeasure)| ≤
        C * (width M:ℝ)^18 * Real.sqrt |s-u| := by
  obtain ⟨C,hC,T,hT⟩ := vector_bound hν hS hp d ψ
  obtain ⟨U,hU,h⟩ := coin_estimate ν b e freq
  have hC₀ := zero_le_one.trans hC
  have hU₀ := zero_le_one.trans hU
  refine ⟨2*U*C,by positivity,T,?_⟩
  intro s u hs hu M f hf P V
  let B := C*(width M:ℝ)^12
  let r := Real.sqrt |s-u|
  have hw : 1 ≤ (width M:ℝ) := by exact_mod_cast (width_pos M : 1 ≤ width M)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hw)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hE (i : ↥(box M)) :
      Square ν (fun σ => Draw.variation (P s σ i) (P u σ i)) (U*B*r^2) ∧
      Square ν (fun σ => ∑ a, |V u σ i a|) (U*B) ∧
      (∫ σ, ∑ a, |V s σ i a-V u σ i a| ∂ν.toMeasure) ≤ U*B*r := by
    obtain ⟨hx,hy,hv,hw,h₁,h₂,h₃⟩ := hT hs hu i.property
    have he : r^2 = |s-u| := Real.sq_sqrt (abs_nonneg _)
    exact h hB hr hx hy hv hw h₁ (by rw [he]; exact h₂) (by rw [he]; exact h₃)
  have hc (x : ℝ) (hx : T < x) (i : ↥(box M)) (a) :
      Continuous (fun σ => V x σ i a) := by
    obtain ⟨h₁,_,h₂,_⟩ := hT hx hx i.property
    exact (coinDerivative_continuous b e freq a).comp (h₁.prodMk h₂)
  have hb := table (ν := ν) (P s) (P u) (V s) (V u) f
    (mul_nonneg hU₀ (zero_le_one.trans hB)) hr
    (fun i a => Flow.entrance_continuous hS s i.val a)
    (fun i a => Flow.entrance_continuous hS u i.val a)
    (hc s hs) (hc u hu) (fun i => (hE i).1) (fun i => (hE i).2.1)
    (fun i => (hE i).2.2) hf
  exact hb.trans (mul_le_mul_of_nonneg_right (price M hU hC) hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
