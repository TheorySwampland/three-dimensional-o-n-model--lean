module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Tensor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Spin.Covariance.Test
import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
import Mathlib.Tactic.Ring

/-! The dipole is the real dot product of its two smeared spin vectors.
Rotating a whole row thus acts solely on the labels of the observed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Symmetry

open Critical Critical.Interaction MeasureTheory
open Uniqueness.Rank.Radial
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Foundation
open Stress.Multiple.Expansion.Window
open scoped InnerProductSpace

variable {ν : Thermal.Bond.State} {S : LatticeFamily}

private def components (ω : Field 2) (f : RealTest) : SpinSpace 2 :=
  WithLp.toLp 2 (fun i => ω (componentTest i f))

private theorem components_push (ω : Field 2) (U : Spin.Frame) (f : RealTest) :
    components (ω.comp (Spin.push U)) f = U.symm (components ω f) := by
  ext i
  change ω (Spin.push U (componentTest i f)) = _
  have h := U.symm.inner_map_eq_flip (components ω f) (EuclideanSpace.single i 1)
  rw [real_inner_comm,EuclideanSpace.inner_single_left,map_one,one_mul] at h
  rw [h,Spin.push_component,map_sum]
  simp only [PiLp.inner_apply,Real.inner_apply,components,map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

private theorem dipole_eq (ω : Field 2) (H : Dipole) :
    H.read ω = ⟪components ω H.1,components ω H.2⟫_ℝ := by
  simp only [Dipole.read,magnetic,PiLp.inner_apply,Real.inner_apply,components,
    Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_re,Complex.add_im,Complex.mul_im]
  refine Eq.trans ?_ (Fin.sum_univ_two
    (fun x => ω (componentTest x H.1) * ω (componentTest x H.2))).symm
  ring_nf
  rfl

open Uniqueness.Rank.Radial.Wall.Read.Symmetry (rotated)

private theorem source_rotate (L : ℕ → Infrared.Row) (G : ℝ → ℝ) (H : Dipole)
    (r w : ℕ → ℝ) (i : ℕ) (U : Spin.Frame) (σ : SpinConfiguration 2) :
    source L G H r w i (rotate U.symm σ) = source L G H r w i σ := by
  have he (A : Dipole) :
      Infrared.sample (L i).raw (L i).z (reciprocal (L i).n (L i).pos) A (rotate U.symm σ) =
        Infrared.sample (L i).raw (L i).z (reciprocal (L i).n (L i).pos) A σ := by
    simp only [Infrared.sample,ContinuousMap.coe_mk,rotated (L i).raw U,
      dipole_eq,components_push,U.symm.inner_map_map]
  simp only [source,Row.probe,inner,ContinuousMap.smul_apply,ContinuousMap.sum_apply,center,
    ContinuousMap.sub_apply,ContinuousMap.const_apply,he]

theorem response_invariant (hS : IsRawField S) (a z : ℕ → Spacing) {L : ℕ → Infrared.Row}
    (hl : ∀ i, Length.Return.Active (L i).state) (G : ℝ → ℝ) (H : Dipole)
    (r w : ℕ → ℝ) (Δ : ℝ) (j i : ℕ) {n : ℕ} (g : Fin n → RealTest) :
    Spin.Invariant (fun l : Spin.Color n =>
      Removal.response hS Δ a z L G H r w (⟨n,l,g⟩ : Block) j i) := by
  intro U l
  let V := source L G H r w i
  let X (k : Spin.Color n) := Removal.amount hS Δ a z j i ⟨n,k,g⟩
  let Y (k : Spin.Color n) (σ) := V σ * X k σ
  have hh (σ) : X l (rotate U.symm σ) = ∑ k, Spin.coefficient U l k * X k σ := by
    let b := scaledMesh (beat j) (a i)
    let y := scaledUnit Δ (beat j) (z i)
    change Spin.product (Real.sqrt 2 • (y.val • S b (rotate U.symm σ))) l g =
      ∑ k, Spin.coefficient U l k * Spin.product (Real.sqrt 2 • (y.val • S b σ)) k g
    rw [rotated hS U (fun _ => y),← Spin.product_push]
    rfl
  have hu : MeasurePreserving (rotate U.symm) (L i).state.toMeasure (L i).state.toMeasure := by
    obtain ⟨β,hβ,h⟩ := hl i
    rw [h]
    exact ⟨(rotateConfig U.symm).measurable,congrArg ProbabilityMeasure.toMeasure
      (rotate_free U.symm (XY.freeState_free hβ.1.le))⟩
  have he : (∫ σ, Y l σ ∂(L i).state.toMeasure) =
      ∫ σ, Y l (rotate U.symm σ) ∂(L i).state.toMeasure := by
    rw [← integral_map hu.aemeasurable (show Continuous (Y l) from V.continuous.mul (X l).continuous).aestronglyMeasurable,
      hu.map_eq]
  change (∫ σ, Y l σ ∂(L i).state.toMeasure) = ∑ k, Spin.coefficient U l k *
    ∫ σ, Y k σ ∂(L i).state.toMeasure
  rw [he]
  have hv (σ) : V (rotate U.symm σ) = V σ := source_rotate ..
  simp only [Y,hv,hh,Finset.mul_sum,mul_left_comm (V _) (Spin.coefficient U l _)]
  rw [integral_finsetSum _ (fun k _ => (integrable_mul (L i).state V (X k)).const_mul _)]
  simp only [integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Symmetry
end
