module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Polarization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Main
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Word
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Pairing.Limit

/-! The zero-tensor kernel on a single heated realization. Its reflection
form and separated Wick majorant use only the row limits of that realization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction
open QFTInfra.CFT QFTInfra.CFT.ScalarStressKernel QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}
    {n : ℕ} {y : Config 2 n} {Δ : ℝ}

open NonGaussian.Pairing
open Collision (powerKernel)

theorem polarized (K : Kernel 2) : IsPolarized (magneticExtension K) := by
  intro m l x _ i
  have he (A : Tensor) :
      magneticExtension K m (Function.update l i (.inr A)) = 0 :=
    magneticExtension_tensor _ (Function.update_self ..)
  simp only [he,Pi.zero_apply]
  exact ⟨⟨fun _ _ => (zero_add _).symm,fun _ _ => (smul_zero ..).symm⟩,by simp,by simp⟩

theorem conformal (h : Reheat.Realization S b a z P) (hS : IsRawField S) (hs : Scales P Δ)
    (hc : Conformal (Reheat.componentKernel P) Δ) :
    (magneticExtension (Reheat.componentKernel P)).IsConformal (fun _ => Δ) := by
  obtain ⟨_,_,_,hk,_⟩ := h.canonical hS hs
  exact isConformal_of_polarized (magneticExtension_smooth (fun m v => (hk m v).1))
    (permutation h hS) (positive h hS) (magneticExtension_primary hc) (polarized _)

theorem comparison (h : Reheat.Realization S b a z P) (hS : IsRawField S) :
    WordBound P :=
  WordBound.of_tendsto h.field (Eventually.of_forall fun i =>
    Infrared.wordBound (Length.in_band (b i).property).1.le (Length.input (b i)) hS
      (fun _ => z i) (a i))

/-- The majorant uses powers at distinct positions only. -/
def Separated (K : Kernel 2) (Δ : ℝ) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) {x : Config 2 m}, Function.Injective x →
    K m l x ≤ pairSum (sameColor l (fun i j => powerKernel Δ (x i) (x j))) Finset.univ

theorem separated (h : Reheat.Realization S b a z P) (hS : IsRawField S) (hs : Scales P Δ) :
    Separated (Reheat.componentKernel P) Δ := by
  obtain ⟨_,_,hr,hk,_,_,hu⟩ := h.canonical hS hs
  intro n l x hx
  have hh := (Crossing.word_wick hr.1 hk
    (Crossing.rescale_bound (comparison h hS) (Real.sqrt_nonneg _)) l x hx).2
  refine hh.trans_eq ?_
  let C := sameColor l (fun i j => Reheat.componentKernel P 2 ![0,0] ![x i,x j])
  let D := sameColor l (fun i j => powerKernel Δ (x i) (x j))
  have he (i j : Fin n) (hij : i ≠ j) : C i j = D i j := by
    simp only [C,D,sameColor,hu 0 0 _ _ (hx.ne hij),ite_true]
    rfl
  exact tendsto_nhds_unique tendsto_const_nhds
    (Crossing.contractions (C := fun _ => C) (D := D)
      (fun i j hij => tendsto_const_nhds.congr fun _ => (he i j hij).symm) Finset.univ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Sphere
end
