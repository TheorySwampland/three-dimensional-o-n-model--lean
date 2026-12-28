module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Exterior.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Exterior.Conditional
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The centered thermal insertion is the prediction onto the
exterior magnetic sigma algebra. Decreasing the radius gives the
associated martingale in the actual magnetic field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open OrderDual (ofDual toDual)
open scoped InnerProductSpace Topology

theorem exteriorSigma_antitone : Antitone exteriorSigma := by
  intro r s hrs
  refine iSup_le fun g => measurable_iff_comap_le.mp ?_
  exact exterior_eval (r := r) ⟨g.val,fun x hx => g.property x (hx.trans_le hrs)⟩

def exteriorFiltration : Filtration (OrderDual Spacing)
    (inferInstance : MeasurableSpace (Field 2)) where
  seq t := exteriorSigma (ofDual t)
  mono' := fun _ _ h => exteriorSigma_antitone h
  le' := fun _ => exteriorSigma_le _

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {r s : Spacing}
    (h : AnnularSource ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
    (hQ : Q ∈ clusterLaws ν S f)
include h hν hf hQ

theorem AnnularSource.conditional (hrs : r ≤ s) :
    insertionAt ν hS f s Q =ᵐ[Q.toMeasure]
      Q.toMeasure[⇑(insertionAt ν hS f r Q) | exteriorSigma s] :=
  Outside.conditional (fun _ => h.exterior_pair hν hf hQ hrs)
    (h.exterior_measurable hν hf hQ s)

theorem AnnularSource.centered (r : Spacing) :
    (∫ ω, insertionAt ν hS f r Q ω ∂Q.toMeasure) = 0 := by
  obtain ⟨a,ha,hl⟩ := hQ
  have ht := h.exterior_limit hν hf (meshRadius_tendsto ha) (rounded_limit hν hS hf ha hl)
    (show Outside r 1 from fun _ _ _ => rfl)
  rw [Outside.integral_pair] at ht
  have he (δ : Spacing) (σ : SpinConfiguration 2) : sample ν hS f δ 1 σ = 1 := rfl
  simp only [he,mul_one,integral_U,zero_div,(show ∀ ω : Field 2, (1 : Test) ω = 1 from fun _ => rfl),one_mul] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem AnnularSource.decays :
    Tendsto (fun r : Spacing => insertionAt ν hS f r Q) atTop (𝓝 0) := by
  obtain ⟨hl,_,hm,_⟩ := (h.recovers hν).energy_range hν hf hQ
  have hp : 0 < energy Q := by linarith only [hl,hm]
  have hr : Tendsto (fun r : Spacing => r.val) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    let s : Spacing := ⟨max b 1,zero_lt_one.trans_le (le_max_right _ _)⟩
    exact (eventually_ge_atTop s).mono fun _ hh => (le_max_left b 1).trans hh
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (((tendsto_rpow_neg_atTop hp).comp hr).congr fun r => (h.norm_insertionAt hν hf hQ r).symm)

theorem AnnularSource.martingale :
    ∃ X : OrderDual Spacing → Field 2 → ℝ, Martingale X exteriorFiltration Q.toMeasure ∧
      ∀ r : Spacing, X (toDual r) =ᵐ[Q.toMeasure] insertionAt ν hS f r Q := by
  let hm := h.exterior_measurable hν hf hQ
  let X (t : OrderDual Spacing) := (hm (ofDual t)).mk _
  have he (t : OrderDual Spacing) : X t =ᵐ[Q.toMeasure] insertionAt ν hS f (ofDual t) Q :=
    (hm _).ae_eq_mk.symm
  refine ⟨X,⟨fun t => (hm (ofDual t)).stronglyMeasurable_mk,?_⟩,fun r => he (toDual r)⟩
  intro i j hij
  exact (condExp_congr_ae (he j)).trans
    ((h.conditional hν hf hQ (show ofDual j ≤ ofDual i from hij)).symm.trans (he i).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
