module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Law

/-! Quantitative one-end replacements. The loss of six powers
comes from the two ordinary fourth moments. No derivatives are taken
of the resulting error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ p : ℝ}
    {x y : Point 2} {r : Spacing}

open Insertion.Radial (Space BoundedOrbit Band)

namespace Table

variable {A : Table ι} {B : Table κ} {C : Table τ}
    {v : Space (magneticExtension K) Δ}

def finiteCost (μ : FieldLaw 2) (G : ScalarStressKernel 2 (Fin 2)) (Δ p : ℝ)
    (A : Table ι) (v : Space G Δ) (B : Table κ) (C : Table τ) : ℝ :=
  enlarge.val ^ p * ‖vector G Δ A - v‖ * (normFour μ B * normFour μ C)

def farCost (μ : FieldLaw 2) (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (A : Table ι) (B : Table κ) (C : Table τ) (v : Space G Δ) : ℝ :=
  ‖vector G Δ C - v‖ * (normFour μ A * normFour μ B)

theorem replacement (r : Spacing) (p : ℝ) {M X Y : ℝ} {a b : Space G Δ}
    (ha : ‖a‖ ≤ r.val ^ (p-3) * M)
    (hb : ‖b‖ ≤ (r.val ^ (-3 : ℝ) * X) * (r.val ^ (-3 : ℝ) * Y)) :
    |⟪a,b⟫_ℝ| ≤ r.val ^ (p-9) * (M * (X * Y)) := by
  refine ((abs_real_inner_le_norm a b).trans
    (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))).trans_eq ?_
  rw [show p-9 = p-3 + (-3) + (-3) by ring, Real.rpow_add r.property,
    Real.rpow_add r.property]
  ring

theorem finite_error (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : A.Represents (magneticExtension K) Δ p v)
    (hb : B.valid) (hd : C.valid) (hr : r.val ≤ 1/32) (h : Separated x y) :
    |triple μ Δ r A B C x y - finite (magneticExtension K) Δ r v B C x y| ≤
      r.val ^ (p-9) * finiteCost μ (magneticExtension K) Δ p A v B C := by
  rw [triple_finite hl.moments hl.law hl.represents hl.conformal ha.valid hb hd hr h,
    finite, ← inner_sub_right, real_inner_comm]
  exact replacement r p (ha.centered hl hp hr x) (outer_pair_norm hl hb hd hr h)

theorem second_error (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : A.valid) (hb : B.Represents (magneticExtension K) Δ p v)
    (hd : C.valid) (hr : r.val ≤ 1/32) (h : Separated x y) :
    |triple μ Δ r A B C x y - finite (magneticExtension K) Δ r v A C y x| ≤
      r.val ^ (p-9) * finiteCost μ (magneticExtension K) Δ p B v A C := by
  rw [triple_comm]
  exact finite_error hl hp hb ha hd hr h.symm

theorem infinity_error (hl : MagneticLaw μ K Δ) (hp : 0 ≤ p)
    (ha : A.valid) (hb : B.valid) (hd : C.Represents (magneticExtension K) Δ p v)
    (hr : r.val ≤ 1) (hab : ((A.approx Δ r x).join (B.approx Δ r y)).valid) :
    |triple μ Δ r A B C x y - infinity (magneticExtension K) Δ r A B v x y| ≤
      r.val ^ (p-9) * farCost μ (magneticExtension K) Δ A B C v := by
  rw [triple_infinity hl.moments hl.represents hl.conformal hd.valid hr hab,
    infinity, infinity, ← inner_sub_left]
  exact replacement r p (hd.radial hl hp hr) (inner_pair_norm hl ha hb hab)

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
