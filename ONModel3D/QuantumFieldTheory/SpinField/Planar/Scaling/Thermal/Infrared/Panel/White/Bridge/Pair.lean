module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Score
import Mathlib.Tactic.Linarith

/-! A true-angle reading predicts one noisy table against all bounded tests of a disjoint table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open Gap.Report (Test)

open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Equator.Window.Ramp Finset
open Ramp.White (same base Sample)
open Screen (output)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {β X : ℝ} {L R : Ramp.Panel}

theorem nonneg (hν : IsFreeBoundaryState β ν) (hd : Disjoint L.support R.support)
    (X : ℝ) (S : Finset Site) : 0 ≤ cmi (Ramp.White.H ν X) L.read (truth S) R.read := by
  have hz : Test (fun _ : Sample => (0:ℝ)) 1 := ⟨measurable_const,by simp⟩
  obtain ⟨q,_,_,h⟩ := Pair.sample (X := X) hν hd S hz (fun _ _ _ => rfl)
  have he := h _ hz (fun _ _ _ => rfl)
  simp only [zero_mul,integral_zero,sub_zero] at he
  linarith

theorem pair (hν : IsFreeBoundaryState β ν) (hd : Disjoint L.support R.support)
    (S : Finset Site) (Z : Query R) (hz : Test Z 1) :
    ∃ q : Ω → ℝ, Test q 1 ∧ DependsOn q (S : Set Site) ∧
      ∀ F : Query L, Test F 1 →
        |(∫ σ, output X R Z σ * output X L F σ ∂ν.toMeasure) -
          ∫ σ, q σ * output X L F σ ∂ν.toMeasure| ≤
          4 * Real.sqrt (cmi (Ramp.White.H ν X) L.read (truth S) R.read) := by
  have ht (Y : Ramp.Panel) {F : Query Y} (hf : Test F 1) :
      Test (fun p : Sample => F (Ramp.White.panel Y p.2)) 1 :=
    hf.comp ((Ramp.White.measurable_panel Y).comp measurable_snd)
  obtain ⟨q,hq,hv,h⟩ := Pair.sample (X := X) hν hd S (ht R hz) (Coupling.read_uses R Z)
  let f (σ : Ω) := q (σ,0)
  have hf : Test f 1 := hq.comp (measurable_id.prodMk measurable_const)
  have he (p : Sample) : q p = f p.1 := by
    apply hv
    rintro (i|j) hj
    · rfl
    simp [truth] at hj
  refine ⟨f,hf,?_,fun F hF => ?_⟩
  · intro σ τ hs
    apply hv
    rintro (i|j) hj
    · exact hs i ((mem_truth _ _).mp hj)
    simp [truth] at hj
  have hb := h _ (ht L hF) (Coupling.read_uses L F)
  simp only [he] at hb
  simp_rw [mul_comm (F _) (Z _),mul_comm (F _) (f _)] at hb
  rw [triple ν X hd hz hF,record ν X L hf hF] at hb
  unfold output
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (nonneg hν hd X S)]
  norm_num
  exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge
