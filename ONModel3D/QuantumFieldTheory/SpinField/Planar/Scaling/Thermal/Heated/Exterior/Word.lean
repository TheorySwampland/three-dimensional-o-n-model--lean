module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Slot
import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The expansion of an interior mixed word into components has mesh-independent coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
    {k n M : ℕ} {X : Config 2 (k+k)} {Y : Config 2 n}

open Dose.Forest (thermal continuous_thermal)
open Reheat.Reconstruction (ends)
open Heat.Sign (coefficient)
open Equator.Rigid (factor)

theorem mark_source (hν : IsFreeBoundaryState betaChi ν) {R : ℕ} (hr : 0 < R)
    {e : LatticeBond} (he : e ∈ incidentBonds (box (M*R))) (σ : SpinConfiguration 2) :
    thermal ν (Unit.T ν) M R e σ = source ν R e.2 (QFTInfra.Lattice.MaximalCorrelation.translate e.1 σ) := by
  have ht := (NonGaussian.Threshold.reflected hν).1.stationary
  simp only [thermal,he,ite_true,Unit.T,source,readings_bondValue ht,bondValue_apply,QFTInfra.Lattice.MaximalCorrelation.translate,
    target,add_zero,zero_add,div_eq_mul_inv,mul_inv_rev]
  have h : (R:ℝ)^3 ≠ 0 := by positivity
  calc
    _ = ((R:ℝ)^3 * ((R:ℝ)^3)⁻¹) * ((Unit.p ν R)⁻¹ *
        (spinTwoPoint ν (Pi.single e.2 1) - bondValue 2 e σ)) := by rw [bondValue_apply,target]; ring
    _ = _ := by rw [mul_inv_cancel₀ h,one_mul,bondValue_apply,target]

theorem spin_product (ν : Bond.State) (S : LatticeFamily) (p : RealTest)
    (R : ℕ) (hr : 0 < R) (z : Fin (k+k) → Site) (l : Fin (k+k) → Fin 2) (σ : SpinConfiguration 2) :
    ∏ j, spin ν S p R hr (l j) (QFTInfra.Lattice.MaximalCorrelation.translate (z j) σ) =
      factor ν S p R hr ^ k * ∏ j, (σ (z j)).val (l j) := by
  simp only [spin,QFTInfra.Lattice.MaximalCorrelation.translate,add_zero,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,factor,← pow_mul,two_mul]

theorem mixed_eq (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (hu : ∀ i, 0 < u i) (X : Config 2 (k+k)) {x : ℕ → Fin n → LatticeBond}
    {d : Fin n → Fin 3} (i : ℕ) (hd : ∀ j, (x i j).2 = d j)
    (hb : ∀ j, x i j ∈ incidentBonds (box ((M+1)*u i))) :
    mixed ν S p M (u i) (hu i) X (x i) =
      ∑ l : Fin (k+k) → Fin 2, coefficient (ends k) l *
        scoreAt ν (centersAt u hu X x) (slot ν S p u hu d l) i := by
  let z := Collision.cell (reciprocal (u i) (hu i)) ∘ X
  let A (σ : SpinConfiguration 2) := ∏ j, thermal ν (Unit.T ν) (M+1) (u i) (x i j) σ
  let B (l : Fin (k+k) → Fin 2) (σ : SpinConfiguration 2) :=
    ∏ j, (σ (z j)).val (l j)
  let c := factor ν S p (u i) (hu i) ^ k
  have hA : Continuous A := continuous_finsetProd _ fun _ _ => continuous_thermal ..
  have hB (l) : Continuous (B l) := continuous_spinProduct (N := 2) l z
  have he (l) : scoreAt ν (centersAt u hu X x) (slot ν S p u hu d l) i =
      ∫ σ, A σ * (c * B l σ) ∂ν.toMeasure := by
    unfold scoreAt moment
    apply integral_congr_ae
    refine .of_forall fun σ => ?_
    dsimp only
    rw [Fintype.prod_sum_type]
    simp only [centersAt,slot,Sum.elim_inl,Sum.elim_inr]
    rw [spin_product]
    exact congrArg (· * (c * B l σ)) (Finset.prod_congr rfl fun j _ => by
      rw [mark_source hν (hu i) (hb j),hd j]).symm
  have hint (l) : Integrable (fun σ => coefficient (ends k) l * (A σ * (c * B l σ))) ν.toMeasure :=
    (continuous_const.mul (hA.mul (continuous_const.mul (hB l)))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [he,← integral_const_mul]
  rw [← integral_finsetSum _ (fun l _ => hint l)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change A σ * insertion ν S p (u i) (hu i) X σ = _
  rw [insertion,gridWord_eq,Heat.Sign.expand,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  change A σ * (c * (coefficient (ends k) l * B l σ)) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
