module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Active.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split

/-!
# Polarization of the active stress

The finite readings are linear in their matrix. The identified limit
on symmetric tests therefore has a linear extension by symmetrization.
The trace and the zero reading vanish already at every positive width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace
open Splitting

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

theorem active_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (hA : A.IsSymm) (B : ℝ) (l : Fin m → Fin 2)
    (hi : Function.Injective (withCenter (Fin.cons x y))) :
    Tendsto (fun t => split G c Δ B 1 ![A] ![x] ![t] m l y)
      (𝓝[>] 0) (𝓝 (active G c Δ B A l x y)) := by
  refine tendsto_iff_seq_tendsto.mpr fun s hs => ?_
  have hu := Active.moving hν hS h ht hn hd hG hA B l [] hs
    (show Fin.cons x y ∈ Active.domain m from hi) tendsto_const_nhds
  simpa only [Active.jet_nil, Active.finite, Active.value, Fin.cons_zero, Fin.tail_cons] using! hu

theorem active_zero (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ)
    (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m) :
    active G c Δ B 0 l x y = 0 := by
  unfold active
  apply Tendsto.limUnder_eq
  simp only [split_one, Insertion.Radial.coefficient, weight_zero, mul_zero, zero_mul,
    Finset.sum_const_zero]
  exact tendsto_const_nhds

theorem active_trace (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ)
    (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m) :
    active G c Δ B 1 l x y = 0 := by
  unfold active
  apply Tendsto.limUnder_eq
  simp only [split_one, Insertion.Radial.coefficient, weight_one, mul_zero, zero_mul,
    Finset.sum_const_zero]
  exact tendsto_const_nhds

theorem active_linear (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p) (hG : Z.Profile ν z G)
    (B : ℝ) (l : Fin m → Fin 2) (hi : Function.Injective (withCenter (Fin.cons x y))) :
    ∃ L : Tensor →ₗ[ℝ] ℝ, ∀ A : Tensor, A.IsSymm → active G c Δ B A l x y = L A := by
  have hv : IsLinearMap ℝ symmetricPart := by
    constructor
    · intro A D
      simp only [symmetricPart, Matrix.transpose_add, smul_add]
      abel
    · intro t A
      simp only [symmetricPart, Matrix.transpose_smul, ← smul_add, smul_comm (1/2 : ℝ) t]
  have hL (A : Tensor) := active_limit hν hS h ht hn hd hG (symmetricPart_symm A) B l hi
  let L := fun A : Tensor => active G c Δ B (symmetricPart A) l x y
  have hlin : IsLinearMap ℝ L := by
    constructor
    · intro A D
      refine tendsto_nhds_unique (hL (A+D)) (((hL A).add (hL D)).congr fun t => ?_)
      simp only [split_one, Insertion.Radial.coefficient, hv.map_add, weight_add, mul_add,
        add_mul, Finset.sum_add_distrib]
    · intro s A
      refine tendsto_nhds_unique (hL (s • A)) (((hL A).const_mul s).congr fun t => ?_)
      simp only [split_one, Insertion.Radial.coefficient, hv.map_smul, weight_smul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨IsLinearMap.mk' L hlin, fun A hA => ?_⟩
  change _ = L A
  have hs : symmetricPart A = A := by
    rw [symmetricPart, hA.eq, ← two_smul ℝ, smul_smul]
    norm_num
  rw [show L A = active G c Δ B (symmetricPart A) l x y from rfl, hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
