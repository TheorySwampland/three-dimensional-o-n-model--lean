module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Linear

/-! The stress state has exact radial degree three. The coefficient of
the physical splitting cancels both magnetic dimensions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Insertion.Radial
open Critical.Interaction hiding radius

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B t : ℝ}

private theorem face_vector (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (ht : UnitRadius t) (htr : t*r < 1) (i : Index) :
    orbit G Δ t (face hr hr' i) =
      energy Δ 2 t • vector G Δ (face (mul_pos ht.1 hr) htr i) := by
  rw [orbit, scaled, vector_eq_state]
  have he : t • (face hr hr' i).point = (face (mul_pos ht.1 hr) htr i).point := by
    change t • ![r • dir i, -(r • dir i)] = ![(t*r) • dir i, -((t*r) • dir i)]
    funext j
    fin_cases j <;> simp [smul_neg, smul_smul]
  rw [he]
  rfl

private theorem energy_coefficient {r : ℝ} (hr : 0 < r) (ht : UnitRadius t)
    (A : Tensor) (i : Index) :
    coefficient Δ B r A i * energy Δ 2 t = t^3 * coefficient Δ B (t*r) A i := by
  rw [coefficient, coefficient, amplitude_mul Δ B ht.1 hr]
  have he : energy Δ 2 t = t^3 * t^(2*Δ-3) := by
    rw [energy_eq Δ 2 ht.1, ← Real.rpow_natCast t 3, ← Real.rpow_add ht.1]
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem flow_split (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : UnitRadius t) {r : ℝ} (hr : 0 < r) (hr' : r < 1) (A : Tensor) :
    flow G Δ t (Shear.splitState G Δ B r A) =
      (t^3) • Shear.splitState G Δ B (t*r) A := by
  have htr : t*r < 1 := (mul_le_of_le_one_left hr.le ht.2).trans_lt hr'
  rw [Shear.splitState, Shear.splitState, dite_eq_left ⟨hr,hr'⟩,
    dite_eq_left ⟨mul_pos ht.1 hr,htr⟩, combine, combine, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, flow_vector hc hb ht, face_vector _ _ hr hr' ht htr,
    smul_smul, smul_smul, energy_coefficient hr ht]

open Scaling NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {Z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K₀ : Kernel 2}

theorem tensor_eigen (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) (ht : UnitRadius t) (a b : Fin 3) :
    flow (magneticExtension K₀) Δ t (tensor K₀ Δ B a b) = t^3 • tensor K₀ Δ B a b := by
  have hc := magneticExtension_conformal hν hS h
  have hb := boundedOrbit hν hS h (fun m l x _ => congrFun (magneticExtension_spin K₀ m l) x) hc
  have hu := Shear.strong_of_scaling hν hS h (part a b) B
  refine tendsto_nhds_unique ((flow _ _ t).continuous.continuousAt.tendsto.comp hu)
    (((hu.comp (tendsto_width ht.1)).const_smul (t^3)).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  exact (flow_split hc hb ht hr.1 hr.2 _).symm

theorem tensor_symmetric (K₀ : Kernel 2) (Δ B : ℝ) (a b : Fin 3) :
    tensor K₀ Δ B a b = tensor K₀ Δ B b a := by
  have he : part a b = part b a := by
    simp only [part, Splitting.symmetricPart, Matrix.transpose_single, add_comm]
  rw [tensor, tensor, he]

theorem part_sum : ∑ i : Fin 3, part i i = (1 : Tensor) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [part, Splitting.symmetricPart, Fin.sum_univ_three, Matrix.single_apply,
      Matrix.one_apply]

private theorem coefficient_sum (Δ B r : ℝ) (d : Index) :
    ∑ i : Fin 3, coefficient Δ B r (part i i) d = 0 := by
  simp only [coefficient, ← Finset.mul_sum]
  have he : (∑ i : Fin 3, weight (part i i) d.1 d.2.1) = weight 1 d.1 d.2.1 := by
    rw [← part_sum, Fin.sum_univ_three, Fin.sum_univ_three, weight_add, weight_add]
  rw [he, weight_one, mul_zero]

theorem tensor_trace (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S Z μ M W K₀ Δ)
    (B : ℝ) : ∑ i, tensor K₀ Δ B i i = 0 := by
  have hu := tendsto_finsetSum (Finset.univ : Finset (Fin 3))
    fun i _ => Shear.strong_of_scaling hν hS h (part i i) B
  refine tendsto_nhds_unique hu (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  have he : 0 < r ∧ r < 1 := hr
  simp only [Shear.splitState, dite_eq_left he, combine]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, coefficient_sum, zero_smul, Finset.sum_const_zero]

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
