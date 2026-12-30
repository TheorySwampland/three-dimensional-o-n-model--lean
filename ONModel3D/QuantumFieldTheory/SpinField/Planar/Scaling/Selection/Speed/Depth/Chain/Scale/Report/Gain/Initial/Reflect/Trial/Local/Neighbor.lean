module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Order.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Known
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pair
import Mathlib.Tactic.Positivity

/-! Compare two resamplings that share only local letters and previously
read spins. On their common region the smaller of the two reserves
covers both samples. -/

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

variable {A : Type} [Fintype A] [Nonempty A] {L R t : ℕ} {P : Sensor A 0 L}
    {T O : Finset Site} {i : Site} {y z : Word A R} {σ τ : Ω}

theorem window_identical {u : Site} (ht : 16 ≤ t) (hu : u ∈ move i (domain t))
    (h : ∀ j ∈ move i (box t), Carrier.extend y j = Carrier.extend z j) :
    P.localError u y = P.localError u z := by
  refine P.localError_word fun j hj => ?_
  have h₁ : j.val ∈ move i (box t) := by
    refine in_window.mpr fun a => ?_
    have h₂ := in_window.mp (mem_filter.mp hj).2 a
    have h₃ := (in_window (t := t-4)).mp hu a
    have h₄ := abs_sub_le (j.val a) (u a) (i a)
    omega
  simpa only [Carrier.extend,dite_eq_left j.property] using h j.val h₁

theorem neighbor [MeasurableSpace A] {k : ℕ} (ht : 16 ≤ t) (hg : Guard (move i (domain t)) O {i} k)
    (hi : i ∈ T) (hT : T ⊆ box R) {W : Word A R × Ω → ℝ} {B : ℝ}
    (hW : Test W B) (hp : ∀ q, 0 ≤ W q)
    (hc : ∀ o ∈ O, ∀ S : Finset Site, S.card ≤ k → Animal.Rooted o S → ∀ q : Word A R × Ω,
      Real.exp (2 * ∑ j ∈ S, if j ∈ move i (domain t) then P.localError j q.1 q.2 else 0) ≤ W q)
    (hy : ∀ j ∈ move i (box t), Carrier.extend y j = Carrier.extend z j)
    (hs : ∀ x, index 0 L x ∈ move i (domain t) → index 0 L x ∉ T → τ x = σ x)
    {f : Ω → ℝ} (hf : Test f 1) (hl : DependsOn f (tile 0 L i : Set Site)) :
    let S := move i (domain t) ∩ T
    |(∫ ξ, f ξ ∂(resample P y S σ).toMeasure) - ∫ ξ, f ξ ∂(resample P z S τ).toMeasure| ≤
      2 * Real.exp (-(decay*k)) * (O.card * Real.exp charge +
        (∫ ξ, W (y,ξ) ∂(resample P y S σ).toMeasure) +
          ∫ ξ, W (z,ξ) ∂(resample P z S τ).toMeasure) := by
  intro S
  let W' (ξ : Ω) := min (W (y,ξ)) (W (z,ξ))
  have h₀ (ξ) : 0 ≤ W' ξ := le_min (hp _) (hp _)
  have htst : Test W' B := by
    refine ⟨(hW.1.comp measurable_prodMk_left).min (hW.1.comp measurable_prodMk_left),fun ξ => ?_⟩
    rw [abs_of_nonneg (h₀ ξ)]
    exact (min_le_left _ _).trans ((le_abs_self _).trans (hW.2 _))
  have hcov (o : Site) (ho : o ∈ O) (D : Finset Site) (hD : D.card ≤ k) (hr : Animal.Rooted o D)
      (ξ : Ω) : Real.exp (2 * ∑ j ∈ D, if j ∈ move i (domain t) then P.localError j y ξ else 0) ≤ W' ξ := by
    refine le_min (hc o ho D hD hr (y,ξ)) ?_
    refine le_trans (le_of_eq ?_) (hc o ho D hD hr (z,ξ))
    refine congrArg (fun x => Real.exp (2*x)) (sum_congr rfl fun j _ => ?_)
    by_cases hj : j ∈ move i (domain t)
    · rw [ite_eq_left hj,ite_eq_left hj,window_identical (P := P) ht hj hy]
    simp only [ite_eq_right hj]
  have he : resample P y S τ = resample P z S τ := by
    have hS : S ⊆ box R := inter_subset_right.trans hT
    have hW' : move i (domain t) ⊆ move i (box t) :=
      map_subset_map.mpr (Critical.Cut.box_subset (Nat.sub_le t 4))
    have he := resample_same P (x := Carrier.extend y) (x' := Carrier.extend z)
      hS hS (fun j hj => hy j (hW' (mem_inter.mp hj).1)) τ
    rwa [restrict_extend,restrict_extend] at he
  have hcmp := Ladder.pair_compare hg (singleton_subset_iff.mpr hi) htst h₀ hcov hf
    (hl.mono (coe_subset.mpr (Block.tile_subset (mem_singleton_self i)))) hs
  rw [← he]
  refine hcmp.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl ?_) ?_) (by positivity))
  · exact integral_mono (htst.integrable _) ((hW.comp measurable_prodMk_left).integrable _)
      fun _ => min_le_left _ _
  · exact integral_mono (htst.integrable _) ((hW.comp measurable_prodMk_left).integrable _)
      fun _ => min_le_right _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
