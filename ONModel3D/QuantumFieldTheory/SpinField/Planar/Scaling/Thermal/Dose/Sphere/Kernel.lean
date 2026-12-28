module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reference.Polarization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Main
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Magnetic

/-! A magnetic radial space on one critical realization. Reflection
positivity is taken along its own integer meshes. The tensor slots
are identically zero and require no stress normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Stress
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.CFT QFTInfra.Foundation
open Uniqueness (Realizes)
open Crossing (Spectrum)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {μ : Spectrum} {Δ : ℝ}
    {m : ℕ} {y : Config 2 m} (d : Bond.Radial Q Δ μ)

/-- Combine the lattice probe and the separated axis normalization. -/
def unit (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (f : RealTest) (a : Spacing) : Spacing :=
  ⟨d.unit.val * (probeUnit ν S f a).val,mul_pos d.unit.property (probeUnit ν S f a).property⟩

theorem point (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) {a : ℕ → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun k => law ν S (probeUnit ν S f) (a k)) atTop (𝓝 Q))
    (l : Fin m → Fin 2) (hy : Function.Injective y) {x : ℕ → Fin m → Site}
    (hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => (unit d ν S f (a k)).val ^ m * spinMoment ν l (x k))
      atTop (𝓝 (d.K m l y)) := by
  have ht := (Equator.Magnetic.tendsto hν hS hf ha hl l hy hx).const_mul (d.unit.val ^ m)
  rw [d.probe_kernel l hy,mul_div_cancel₀ _ (pow_pos d.unit.property _).ne'] at ht
  exact ht.congr fun _ => by rw [unit,mul_pow,mul_assoc]

private def zeroTensor : Calibration := ⟨fun _ => 1,fun _ _ => 1,fun _ _ => 0,1⟩

private theorem reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q)
    (l : Fin m → Fin 2 ⊕ Tensor) (hy : Function.Injective y)
    {x : ℕ → Fin m → Site}
    (hx : Tendsto (fun k => position (integerMesh k) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun j => word ν 0 1 (unit d ν S f) zeroTensor
      (integerMesh (u j - 1)) (u j - 1) (referenceSlot ∘ l) (x (u j - 1))) atTop
      (𝓝 (magneticExtension d.K m l y)) := by
  rcases Stress.word_cases l with ⟨v,rfl⟩ | ⟨i,A,hi⟩
  · simp only [word_reference_spin,magneticExtension_spin]
    let a := fun j => integerMesh (u j - 1)
    have ht : Tendsto (fun j => u j - 1) atTop atTop :=
      (tendsto_sub_atTop_nat 1).comp h.strict.tendsto_atTop
    have he : a = fun j => reciprocal (u j) (h.pos j) := by
      funext j
      apply Subtype.ext
      simp only [a,integerMesh,inverseWidth,reciprocal,Nat.succPNat_coe,Nat.succ_eq_add_one,
        Nat.sub_add_cancel (h.pos j)]
    have hl : Tendsto (fun j => law ν S (probeUnit ν S f) (a j)) atTop (𝓝 Q) := by
      rw [he]
      exact h.limit.1
    exact point d hν hS hf (integerMesh_vanishing.comp ht) hl v hy (x := fun j => x (u j - 1))
      (hx.comp ht)
  · rw [magneticExtension_tensor d.K hi]
    refine tendsto_const_nhds.congr fun _ => ?_
    change 0 = _
    unfold Fixed.word
    symm
    apply integral_eq_zero_of_ae
    refine Eventually.of_forall fun σ => Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi,referenceSlot,reading,readTensor,readPart,template,stress]

theorem permutation (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor)
    (y : Config 2 m) (hy : Function.Injective y) (π : Equiv.Perm (Fin m)) :
    magneticExtension d.K m (l ∘ π) (y ∘ π) = magneticExtension d.K m l y := by
  refine tendsto_nhds_unique
    (reference d hν hS hf h (l ∘ π) (hy.comp π.injective) (tendsto_meshConfig (y ∘ π))) ?_
  apply (reference d hν hS hf h l hy (tendsto_meshConfig y)).congr
  intro j
  unfold Fixed.word
  apply integral_congr_ae
  let k := u j - 1
  exact Eventually.of_forall fun σ => (Equiv.prod_comp π fun i =>
    reading 0 1 (unit d ν S f) zeroTensor (integerMesh k) k (referenceSlot (l i))
      (QFTInfra.Lattice.MaximalCorrelation.translate (meshSite k (y i)) σ)).symm

open QFTInfra.CFT.ScalarStressKernel

set_option maxHeartbeats 600000 in
theorem positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) : (magneticExtension d.K).IsReflectionPositive := by
  intro n v c
  have hp (x y : PositiveWord 2 (Fin 2)) :
      Tendsto (fun j => Stress.Fixed.Construction.Mirror.pairing ν 0 1
        (unit d ν S f) zeroTensor (u j - 1) x y) atTop
        (𝓝 (reflectedPairing (magneticExtension d.K) x y)) := by
    simp only [Stress.Fixed.Construction.Mirror.pairing_eq_word]
    exact reference d hν hS hf h (Fin.append (transform Stress.Fixed.Construction.Mirror.frame ∘ x.label) y.label)
      (Stress.Fixed.Construction.Mirror.reflected_distinct x y)
      (x := fun k => Stress.Fixed.Construction.Mirror.centers k x y)
      (Stress.Fixed.Construction.Mirror.tendsto_centers x y)
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (hp (v i) (v j)).const_mul (c i*c j)
  have hu : Tendsto (fun j => u j - 1) atTop atTop :=
    (tendsto_sub_atTop_nat 1).comp h.strict.tendsto_atTop
  exact ge_of_tendsto ht (hu.eventually
    (Stress.Fixed.Construction.Mirror.pairing_nonneg 0 1 (unit d ν S f) zeroTensor hν v c))

theorem polarized : IsPolarized (magneticExtension d.K) := by
  intro n l x _ i
  have he (A : Tensor) :
      magneticExtension d.K n (Function.update l i (.inr A)) = 0 :=
    magneticExtension_tensor _ (Function.update_self ..)
  simp only [he,Pi.zero_apply]
  exact ⟨⟨fun _ _ => (zero_add _).symm,fun _ _ => (smul_zero ..).symm⟩,by simp,by simp⟩

theorem conformal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Realizes ν S f u Q) :
    (magneticExtension d.K).IsConformal (fun _ => Δ) :=
  isConformal_of_polarized (magneticExtension_smooth (fun m v => (d.separated m v).1))
    (permutation d hν hS hf h) (positive d hν hS hf h)
      (magneticExtension_primary d.conformal) (polarized d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Sphere
end
