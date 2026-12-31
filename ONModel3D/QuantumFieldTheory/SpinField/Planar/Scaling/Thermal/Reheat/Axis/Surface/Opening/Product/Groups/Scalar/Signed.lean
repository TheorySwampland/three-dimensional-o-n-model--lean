module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Scalar.Aligned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Affine normalization and linearity extend the separated conditional prediction
to arbitrary uniformly bounded real readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram Set Bornology
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Recovery.Plane.Contact (sampledInformation)
open Recovery.Strong.Mesh (field)
open scoped Topology

private theorem conditional_sum {Ξ ι I : Type*} [MeasurableSpace Ξ] [Fintype I]
    {ρ : Measure Ξ} {μ : FieldLaw 2} {β : ℕ → Length.Band}
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2} {j : ι → ℕ} {V : Ultrafilter ι}
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hg : MeasurePreserving g ρ μ.toMeasure)
    {X : I → ι → Config → ℝ} {D : ℕ → MeasurableSpace Config}
    (hX : ∀ i p, MemLp (X i p) 2 (XY.freeState (β (j p))).toMeasure)
    (hS : ∀ i, Scalar ρ μ π g j V (fun p => (XY.freeState (β (j p))).toMeasure[X i p | D (j p)])) :
    Scalar ρ μ π g j V (fun p => (XY.freeState (β (j p))).toMeasure[(∑ i, X i p) | D (j p)]) := by
  have h := Scalar.sum Finset.univ hπ hg (fun i _ => hS i)
    (fun i _ p => (hX i p).condExp one_le_two)
  refine Scalar.congr h hπ (.of_forall fun p => ?_)
  have he := (condExp_finsetSum (μ := (XY.freeState (β (j p))).toMeasure) (f := fun i => X i p)
    (s := Finset.univ) (fun i _ => (hX i p).integrable one_le_two) (D (j p))).symm
  convert he using 1
  funext σ
  rw [Finset.sum_apply]

set_option maxHeartbeats 1400000 in
/-- Conditioning the product of arbitrary bounded real readings on the separated
record preserves the magnetic scalar property of the jointly supported weight. -/
theorem aligned_project_scalar {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Length.Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {t : ℕ → ℝ}
    (r : Realization ρ β μ π g (fun n => field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ) (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹) (hi : Expands r)
    {C Z H : Set ℂ} (hC : IsCompact C) (hZ : IsCompact Z) (hCZ : Disjoint C Z)
    (hH : IsBounded H)
    {V : Ultrafilter ι} {j : ι → ℕ} {d W : ι → Config → ℝ} {D : ℕ → MeasurableSpace Config}
    (hd : ∀ p, Measurable[sampledInformation (a (j p)) C] (d p))
    (hW : ∀ p, Measurable[sampledInformation (a (j p)) H] (W p))
    {M : ℝ} (hM : 0 ≤ M) (hdb : ∀ p σ, |d p σ| ≤ M) (hWb : ∀ p σ, |W p σ| ≤ M)
    (hScalarW : Scalar ρ μ π g j V W)
    (hDZ : ∀ n, D n ≤ sampledInformation (a n) Z)
    {J : MeasurableSpace (Field 2)} (hD : Transports ρ β μ π g D J)
    (hj : Tendsto j V atTop) :
    Scalar ρ μ π g j V (fun p => (XY.freeState (β (j p))).toMeasure[fun σ => d p σ * W p σ | D (j p)]) := by
  let _ : MeasurableSpace (Field 2) := instMeasurableSpaceField 2
  let c := M+1
  have hc : 0 < c := lt_add_of_le_of_pos hM zero_lt_one
  have hc₂ : 0 < 2*c := mul_pos zero_lt_two hc
  let d₀ (b : Bool) (p : ι) (σ : Config) := if b then (d p σ+c)/(2*c) else 1
  let W₀ (b : Bool) (p : ι) (σ : Config) := if b then (W p σ+c)/(2*c) else 1
  have hUnit {x : ℝ} (hx : |x| ≤ M) : 0 ≤ (x+c)/(2*c) ∧ (x+c)/(2*c) ≤ 1 := by
    have hb := abs_le.mp hx
    exact ⟨div_nonneg (by dsimp [c]; linarith) hc₂.le,(div_le_one₀ hc₂).mpr (by dsimp [c]; linarith)⟩
  have hd₀ (b : Bool) (p : ι) : Measurable[sampledInformation (a (j p)) C] (d₀ b p) := by
    cases b
    · exact measurable_const
    · exact ((hd p).add measurable_const).div_const _
  have hW₀ (b : Bool) (p : ι) : Measurable[sampledInformation (a (j p)) H] (W₀ b p) := by
    cases b
    · exact measurable_const
    · exact ((hW p).add measurable_const).div_const _
  have hd₀b (b : Bool) (p : ι) (σ : Config) : 0 ≤ d₀ b p σ ∧ d₀ b p σ ≤ 1 := by
    cases b
    · exact ⟨zero_le_one,le_rfl⟩
    · exact hUnit (hdb p σ)
  have hW₀b (b : Bool) (p : ι) (σ : Config) : 0 ≤ W₀ b p σ ∧ W₀ b p σ ≤ 1 := by
    cases b
    · exact ⟨zero_le_one,le_rfl⟩
    · exact hUnit (hWb p σ)
  have hWm (p : ι) : MemLp (W p) 2 (XY.freeState (β (j p))).toMeasure :=
    MemLp.of_bound ((hW p).mono (Recovery.Cell.information_le _) le_rfl).aestronglyMeasurable M
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hWb p σ))
  have hScalarW₀ (b : Bool) : Scalar ρ μ π g j V (W₀ b) := by
    cases b
    · exact Scalar.const r.field 1
    · have hsum := Scalar.add hScalarW (Scalar.const r.field c) r.mesh r.field hWm (fun _ => memLp_const _)
      have h := Scalar.smul hsum r.mesh r.field (fun p => (hWm p).add (memLp_const c)) (2*c)⁻¹
      change Scalar ρ μ π g j V (fun p σ => (W p σ + c) / (2*c))
      simpa only [div_eq_mul_inv,mul_comm] using h
  let P (i : Bool × Bool) (p : ι) (σ : Config) := d₀ i.1 p σ * W₀ i.2 p σ
  let k (i : Bool × Bool) : ℝ := (if i.1 then 2 else -1) * (if i.2 then 2 else -1) * c^2
  let Q (i : Bool × Bool) (p : ι) := k i • P i p
  have hPi (i : Bool × Bool) (p : ι) : MemLp (P i p) 2 (XY.freeState (β (j p))).toMeasure := by
    have hm : Measurable (P i p) :=
      ((hd₀ i.1 p).mono (Recovery.Cell.information_le _) le_rfl).mul
        ((hW₀ i.2 p).mono (Recovery.Cell.information_le _) le_rfl)
    exact mem_unit hm fun σ => ⟨mul_nonneg (hd₀b i.1 p σ).1 (hW₀b i.2 p σ).1,
      (mul_le_of_le_one_right (hd₀b i.1 p σ).1 (hW₀b i.2 p σ).2).trans (hd₀b i.1 p σ).2⟩
  have hQS (i : Bool × Bool) : Scalar ρ μ π g j V (fun p => (XY.freeState (β (j p))).toMeasure[Q i p | D (j p)]) := by
    have h := aligned_project_unit r hS hR ht he hi hC hZ hCZ hH
      (hd₀ i.1) (hd₀b i.1) (hW₀ i.2) (hW₀b i.2) (hScalarW₀ i.2) hDZ hD hj
    refine Scalar.congr (Scalar.smul h r.mesh r.field (fun p => (hPi i p).condExp one_le_two) (k i)) r.mesh ?_
    exact .of_forall fun p => (condExp_smul (μ := (XY.freeState (β (j p))).toMeasure) (k i) (P i p) (D (j p))).symm
  have hsum := conditional_sum r.mesh r.field (X := Q)
    (fun i p => (hPi i p).const_mul (k i)) hQS
  refine Scalar.congr hsum r.mesh (.of_forall fun p => ?_)
  have heq : (∑ i, Q i p) = fun σ => d p σ * W p σ := by
    funext σ
    simp only [Finset.sum_apply,Fintype.sum_prod_type,Fintype.sum_bool,Q,k,P,d₀,W₀,Pi.smul_apply,
      smul_eq_mul,ite_true,ite_false,Bool.false_eq_true]
    field_simp
    ring
  exact condExp_congr_ae (.of_forall fun σ => congrFun heq σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
