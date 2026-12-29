module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Action
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component
import IsingI.Dilation
import UniqueCFT.Limit.Transport

/-! One-sided strong continuity of the dilation on bounded field tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open Collision (HasProducts)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i} {a ε : ℝ}

variable {r B : ℝ} {v w : Magnetic Q} {F : Test}

variable {Δ : ℝ} {s : ℕ → Spacing} (hs : Scales Q Δ)
    (hle : ∀ i, 1 ≤ (s i).val) (ht : Tendsto (fun i => (s i).val) atTop (𝓝 1))
include hle ht

theorem tangent (Δ : ℝ) (ω : Field 2) :
    Tendsto (fun i => field Δ (reciprocalScale (s i)) ω) atTop (𝓝 ω) := by
  let L (j : ℕ) : RealTest →L[ℝ] RealTest :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (Dilation.space (s j))
  let I := ContinuousLinearMap.id ℝ RealTest
  have hl : Tendsto L atTop (𝓝 I) :=
    IsingI.tendsto_dilateTest (fun j => (s j).property) hle ht
  let B := insert I (Set.range L)
  let t (j : ℕ) : ↥B := ⟨L j,Set.mem_insert_of_mem _ (Set.mem_range_self _)⟩
  let b : ↥B := ⟨I,Set.mem_insert _ _⟩
  have hv : Tendsto t atTop (𝓝 b) := tendsto_subtype_rng.mpr hl
  let T (c : ↥B) : Field 2 := assemble (fun i => (component i ω).comp c.val)
  have hc : Continuous T := by
    have hb : Bornology.IsVonNBounded ℝ B := hl.isCompact_insert_range.isVonNBounded ℝ
    apply (continuous_assemble 2).comp
    exact continuous_pi fun i => (UniqueCFT.continuous_field_comp_bounded hb).comp
      ((continuous_const (y := component i ω)).prodMk continuous_id)
  have hm := (ht.inv₀ one_ne_zero).rpow_const (p := Δ-3) (Or.inl (by norm_num))
  have hh := hm.smul ((hc.tendsto b).comp hv)
  rw [inv_one,Real.one_rpow,one_smul,show T b = ω from assemble_component ω] at hh
  refine hh.congr fun i => ?_
  have hi : T (t i) = ω.comp (Dilation.pull (s i)) :=
    assemble_component (ω.comp (Dilation.pull (s i)))
  change (s i).val⁻¹ ^ (Δ-3) • T (t i) = _
  rw [hi,field]
  change _ = (s i).val⁻¹ ^ (Δ-3) • ω.comp
    (Dilation.pull (reciprocalScale (reciprocalScale (s i))))
  rw [show reciprocalScale (reciprocalScale (s i)) = s i from Subtype.ext (inv_inv _)]

theorem at_probe (F : Test) :
    Tendsto (fun i => action hs (reciprocalScale (s i)) (probe Q F)) atTop (𝓝 (probe Q F)) := by
  let G i := resize Δ (reciprocalScale (s i)) F - F
  have hi : Tendsto (fun i => ‖probe Q (G i)‖^2) atTop (𝓝 0) := by
    simp only [probe_sq]
    rw [← integral_zero (μ := Q.toMeasure) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (‖F‖+‖F‖)^2)
      (fun i => (G i * G i).continuous.aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro i
      refine Eventually.of_forall fun ω => ?_
      change ‖G i ω * G i ω‖ ≤ _
      rw [norm_mul,← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))) _
    · refine Eventually.of_forall fun ω => ?_
      have hg : Tendsto (fun i => G i ω) atTop (𝓝 (F ω - F ω)) :=
        ((F.continuous.tendsto _).comp (tangent hle ht Δ ω)).sub_const _
      rw [sub_self] at hg
      change Tendsto (fun i => G i ω * G i ω) atTop (𝓝 0)
      simpa only [zero_mul] using hg.mul hg
  have hh := hi.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] at hh
  refine tendsto_iff_dist_tendsto_zero.mpr (hh.congr fun i => ?_)
  rw [dist_eq_norm,action_probe]
  exact congrArg norm (map_sub (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Outer
end
