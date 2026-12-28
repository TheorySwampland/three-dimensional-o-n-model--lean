module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Contraction

/-! Replacement at infinity for arbitrary centers, including a
finite window containing the origin. The contraction only sees the
unit-ball locality of the two finite families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space)

namespace Table

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {A : Table ι} {B : Table κ}
    {C : Table τ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ p : ℝ}
    {v : Space (magneticExtension K) Δ} {x y : Point 2} {r : Spacing}

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)

/-- The two finite magnetic polynomials regarded as one local vector. -/
def localPair (ha : A.valid) (hb : B.valid) (hr : r.val ≤ 1/32) (hxy : Separated x y) :
    Space (magneticExtension K) Δ :=
  contracted hν hS h _ (ha.pair hb Δ hr hxy)

theorem localPair_norm (ha : A.valid) (hb : B.valid) (hr : r.val ≤ 1/32)
    (hxy : Separated x y) :
    ‖localPair hν hS h ha hb hr hxy‖ ≤
      (r.val ^ (-3 : ℝ) * normFour μ A) * (r.val ^ (-3 : ℝ) * normFour μ B) := by
  have hl := magneticLaw hν hS h
  have he := contracted_norm hν hS h (ha.pair hb Δ hr hxy)
  rw [normFour_approx hl.moments hl.law ha.good.compact,
    normFour_approx hl.moments hl.law hb.good.compact] at he
  exact he

theorem localPair_eq (ha : A.valid) (hb : B.valid) (hr : r.val ≤ 1/32)
    (hxy : Separated x y) (hx : x = 0 ∨ r.val ≤ radius x) (hy : y = 0 ∨ r.val ≤ radius y) :
    localPair hν hS h ha hb hr hxy =
      vector (magneticExtension K) Δ ((A.approx Δ r x).join (B.approx Δ r y)) :=
  contracted_eq hν hS h _ (ha.pair_valid hb Δ hr hxy hx hy)

theorem localPair_triple (ha : A.valid) (hb : B.valid) (hd : C.valid)
    (hr : r.val ≤ 1/32) (hxy : Separated x y) :
    triple μ Δ r A B C x y =
      ⟪vector (magneticExtension K) Δ (C.approx Δ r 0),
        localPair hν hS h ha hb hr hxy⟫_ℝ := by
  rw [real_inner_comm, localPair, contracted_inner hν hS h _ (hd.origin Δ (small_le hr))]
  simp only [triple, value_join]

theorem far_error (hp : 0 ≤ p) (ha : A.valid) (hb : B.valid)
    (hd : C.Represents (magneticExtension K) Δ p v)
    (hr : r.val ≤ 1/32) (hxy : Separated x y) :
    |triple μ Δ r A B C x y - ⟪v,localPair hν hS h ha hb hr hxy⟫_ℝ| ≤
      r.val ^ (p-9) * farCost μ (magneticExtension K) Δ A B C v := by
  rw [localPair_triple hν hS h ha hb hd.valid hr hxy, ← inner_sub_left]
  exact replacement r p (hd.radial (magneticLaw hν hS h) hp (small_le hr))
    (localPair_norm hν hS h ha hb hr hxy)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
