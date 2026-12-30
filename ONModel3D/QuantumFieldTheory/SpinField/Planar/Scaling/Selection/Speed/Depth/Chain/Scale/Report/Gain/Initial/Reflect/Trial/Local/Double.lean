module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Local.Neighbor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Average a comparison on the small resampling sets twice. The tower
property returns the two full conditional laws and their reserves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open ProbabilityTheory
open Stress.Fixed.Construction (Animal.Rooted)
open Stress.Fixed.Construction.Mesh.Root.Probe
open Recovery.Layer.Band (domain rim depth guard rate rate_pos prefactor prefactor_pos long)
open scoped ProbabilityTheory
open scoped Classical
local notation "Ω" => SpinConfiguration 2

private theorem double {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F G M N : Ω → ℝ} {e a B : ℝ} (hF : Test F 1) (hG : Test G 1) (hM : Test M B) (hN : Test N B)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, |F x - G y| ≤ e * (a + M x + N y)) :
    |(∫ x, F x ∂μ) - ∫ y, G y ∂ν| ≤ e * (a + (∫ x, M x ∂μ) + ∫ y, N y ∂ν) := by
  have h₁ : ∀ᵐ x ∂μ, |F x - ∫ y, G y ∂ν| ≤ e * (a + M x + ∫ y, N y ∂ν) := by
    filter_upwards [h] with x hx
    have hl := integral_mono_ae (((integrable_const _).sub (hG.integrable ν)).abs)
      (((integrable_const _).add (hN.integrable ν)).const_mul e) hx
    refine le_trans (le_of_eq ?_) (abs_integral_le_integral_abs.trans (hl.trans_eq ?_))
    · rw [integral_sub' (integrable_const _) (hG.integrable ν),integral_const,probReal_univ,one_smul]
    · rw [integral_const_mul,integral_add' (integrable_const _) (hN.integrable ν),integral_const,
        probReal_univ,one_smul]
  have hl := integral_mono_ae (((hF.integrable μ).sub (integrable_const _)).abs)
    ((((integrable_const _).add (hM.integrable μ)).add (integrable_const _)).const_mul e) h₁
  refine le_trans (le_of_eq ?_) (abs_integral_le_integral_abs.trans (hl.trans_eq ?_))
  · rw [integral_sub' (hF.integrable μ) (integrable_const _),integral_const,probReal_univ,one_smul]
  · rw [integral_const_mul,integral_add' ((integrable_const _).add (hM.integrable μ)) (integrable_const _),
      integral_add' (integrable_const _) (hM.integrable μ),integral_const,integral_const,probReal_univ,one_smul,one_smul]

variable {A : Type} [Fintype A] [Nonempty A] {L R t : ℕ} {P : Sensor A 0 L}
    {T O : Finset Site} {i : Site} {y z : Word A R} {σ τ : Ω}

/-- Only letters and known spins near the observed cell have to agree. -/
theorem full_pair {k : ℕ} (ht : 16 ≤ t) (hg : Guard (move i (domain t)) O {i} k)
    (hi : i ∈ T) (hT : T ⊆ box R) {W : Word A R × Ω → ℝ} {B : ℝ}
    [MeasurableSpace A] (hW : Test W B) (hp : ∀ q, 0 ≤ W q)
    (hc : ∀ o ∈ O, ∀ S : Finset Site, S.card ≤ k → Animal.Rooted o S → ∀ q : Word A R × Ω,
      Real.exp (2 * ∑ j ∈ S, if j ∈ move i (domain t) then P.localError j q.1 q.2 else 0) ≤ W q)
    (hy : ∀ j ∈ move i (box t), Carrier.extend y j = Carrier.extend z j)
    (hs : ∀ x, index 0 L x ∈ move i (box t) \ T → σ x = τ x)
    {f : Ω → ℝ} (hf : Test f 1) (hl : DependsOn f (tile 0 L i : Set Site)) :
    |(∫ ξ, f ξ ∂(resample P y T σ).toMeasure) - ∫ ξ, f ξ ∂(resample P z T τ).toMeasure| ≤
      2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge +
        (∫ ξ, W (y,ξ) ∂(resample P y T σ).toMeasure) +
          ∫ ξ, W (z,ξ) ∂(resample P z T τ).toMeasure) := by
  let S := move i (domain t) ∩ T
  have hy' : Test (fun ξ => W (y,ξ)) B := hW.comp measurable_prodMk_left
  have hz' : Test (fun ξ => W (z,ξ)) B := hW.comp measurable_prodMk_left
  have hS : S ⊆ T := inter_subset_right
  rw [← resample_tower (P := P) (y := y) (σ := σ) hS hf,← resample_tower (P := P) (y := z) (σ := τ) hS hf,
    ← resample_tower (P := P) (y := y) (σ := σ) hS hy',← resample_tower (P := P) (y := z) (σ := τ) hS hz']
  refine double (resample_test hf) (resample_test hf) (resample_test hy') (resample_test hz') ?_
  filter_upwards [resample_fixed] with x hx
  filter_upwards [resample_fixed] with w hw
  refine neighbor ht hg hi hT hW hp hc hy (fun a ha ha' => ?_) hf hl
  have hsub : move i (domain t) ⊆ move i (box t) :=
    map_subset_map.mpr (Critical.Cut.box_subset (Nat.sub_le t 4))
  rw [hx a ha',hw a ha',hs a (mem_sdiff.mpr ⟨hsub ha,ha'⟩)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
