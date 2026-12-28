module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single.Color

/-! Primary covariance for a single magnetic point-split insertion.
Similarity follows from the finite angular response. Inversion uses
the axial comparison with no stress spectators, followed by the
one-tensor cocycle. The normalization is arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter Matrix Stress.Geometry Stress.Inversion ScalarStressKernel
open Splitting (symmetricPart symmetricPart_symm)

namespace Shear.Single

variable {K : Kernel 2} {Δ B : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)}

open Stress.Geometry.Color (kernel kernel_traceless)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

include hν hS h

theorem inversion_one (B : ℝ) (c : ℕ → Fin 2) :
    StressTensor.Primary.Inverts Δ (kernel (polarized hν hS h B) c) 1 := by
  have hg := polarized hν hS h B
  intro m v u hv A hv0 hu0
  exact StressTensor.Primary.inverts_of_axial (k := 0) (kernel_traceless hg c)
    (kernel_similar hg (similar hν hS h B) c _)
    (kernel_axial_on hg (regular hν hS h B) (splitting hν hS h B) (angular hν hS h B)
      (small_zero hν hS h B) (inversion_zero h.primary B) c) v u hv A hv0 hu0

theorem inverts (B : ℝ) (m : ℕ) (l : Fin m → Fin 2 ⊕ Tensor) :
    Inverts (ordered K Δ B) Δ l := by
  have hc := magneticExtension_conformal hν hS h
  cases m with
  | zero => exact magnetic_inverts hc _ l
  | succ m =>
    rw [← Fin.cons_self_tail l]
    cases he : l 0 with
    | inl i => exact spin_inverts hc B i _
    | inr A =>
      rcases cases_label (Fin.tail l) with ⟨v,hv⟩ | ⟨i,D,hi⟩
      · rw [hv]
        exact invert_first (polarized hν hS h B) (inversion_one hν hS h B) A v
      · exact other_inverts K Δ B (i := i) (D := D) (by rw [Fin.cons_succ]; exact hi)

theorem primary (B : ℝ) : (ordered K Δ B).IsPrimary (fun _ => Δ) := by
  intro m l p hp
  exact ⟨similar hν hS h B m l p hp, inverts hν hS h B m l p hp⟩

omit hν hS h in
theorem value (K : Kernel 2) (Δ B : ℝ) {A : Tensor} (hA : A.IsSymm)
    (l : Fin n → Fin 2) (x : Point 2) (y : Config 2 n) :
    ordered K Δ B (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y) =
      single K Δ B A l (x,y) := by
  rw [ordered_head, head_eq_single, symm_part hA]

end Shear.Single

namespace Shear

open Single
open StressTensor.Primary (move)

variable {K : Kernel 2} {Δ : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {A : Tensor}
variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

include hν hS h

theorem single_similar (B : ℝ) (hA : A.IsSymm) (l : Fin n → Fin 2)
    (hx : Function.Injective (Fin.cons x y)) (Q : Tensor) (b : Point 2) (r : ℝ)
    (hQ : Q.transpose * Q = 1) (hr : 0 < r) :
    single K Δ B (Q*A*Q.transpose) l (r • Q.mulVec x + b, fun i => r • Q.mulVec (y i) + b) =
      r ^ (-(3+(n:ℝ)*Δ)) * single K Δ B A l (x,y) := by
  have he := Single.similar hν hS h B _ (Fin.cons (.inr A) (.inl ∘ l))
    _ hx Q b r hQ hr
  rw [Fin.comp_cons, Fin.comp_cons] at he
  have hs : scaling Δ (Fin.cons (.inr A) (.inl ∘ l)) r = r ^ (-(3+(n:ℝ)*Δ)) := by
    simp [scaling, Fin.sum_univ_succ, dimension]
    congr 1
    ring
  rw [hs, Single.value K Δ B hA] at he
  exact (Single.value K Δ B (conjugate_symm Q hA) l (move Q b r x) (move Q b r ∘ y)).symm.trans he

theorem single_invert (B : ℝ) (hA : A.IsSymm) (l : Fin n → Fin 2)
    (hx : Function.Injective (Fin.cons x y)) (hx0 : x ≠ 0) (hy0 : ∀ i, y i ≠ 0) :
    single K Δ B ((QFTInfra.CFT.reflection x)*A*(QFTInfra.CFT.reflection x).transpose) l
        (inversion x, inversion ∘ y) =
      (radius x ^ 6 * (∏ i, radius (y i)^(2*Δ))) * single K Δ B A l (x,y) := by
  have h₀ : ∀ i, (Fin.cons x y : Config 2 (n+1)) i ≠ 0 := by
    intro i
    cases i using Fin.cases
    · exact hx0
    · exact hy0 _
  have he := Single.inverts hν hS h B _ (Fin.cons (.inr A) (.inl ∘ l)) _ hx h₀
  rw [reflected_cons, Fin.comp_cons, factor_tensor, Single.value K Δ B hA] at he
  exact (Single.value K Δ B (conjugate_symm (QFTInfra.CFT.reflection x) hA) l
    (inversion x) (inversion ∘ y)).symm.trans he

end Shear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
