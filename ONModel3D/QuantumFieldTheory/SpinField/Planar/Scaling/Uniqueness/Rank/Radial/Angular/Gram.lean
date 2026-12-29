module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Definition
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Keep the real and imaginary parts of one signed magnetic word in
orthogonal real components. The norm is then a single charge reading,
with the reflected signs reversed before concatenation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

abbrev ComplexSpace (K : Kernel 2) (Δ : ℝ) :=
  WithLp 2 (Magnetic K Δ × Magnetic K Δ)

def part (K : Kernel 2) (Δ : ℝ) (a : Sheet) (f : ℂ → ℝ) :=
  ∑ l : Spin.Color a.n, f (product a.q l) • basis (magneticExtension K) Δ (a.word l)

def signed (K : Kernel 2) (Δ : ℝ) (a : Sheet) : ComplexSpace K Δ :=
  WithLp.toLp 2 (part K Δ a Complex.re,part K Δ a Complex.im)

theorem reverse_product (q : Fin n → Bool) (l : Spin.Color n) :
    product (fun i => !(q i)) l = conj (product q l) := by
  unfold Thermal.Dose.Neutral.Fourier.product
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases h : q i <;> simp [leg,h,apply_ite (conj : ℂ → ℂ)]

theorem join_product (q : Fin n → Bool) (p : Fin m → Bool) (l : Spin.Color n)
    (k : Spin.Color m) :
    product (Fin.append q p) (Fin.append l k) = product q l * product p k := by
  unfold Thermal.Dose.Neutral.Fourier.product
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem signed_gram (g : Geometry K Δ) (a b : Sheet) :
    ⟪signed K Δ a,signed K Δ b⟫_ℝ = gram K Δ a b := by
  rw [WithLp.prod_inner_apply,gram,reading,← Equiv.sum_comp (Fin.appendEquiv (α := Fin 2) a.n b.n),
    Fintype.sum_prod_type]
  simp only [signed,WithLp.ofLp_toLp,part,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basis_inner g.conformal]
  change (product b.q j).re * ((product a.q i).re * _) +
      (product b.q j).im * ((product a.q i).im * _) =
    (product (Fin.append (fun k => !(a.q k)) b.q) (Fin.append i j)).re *
      cylinder (magneticExtension K) Δ (Fin.append i j) (Fin.append a.outer b.z)
  rw [join_product,reverse_product,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  change _ + _ = _ * cylinder (magneticExtension K) Δ
    (Fin.append (a.word i).label (b.word j).label)
    (Fin.append (a.word i).outer (b.word j).point)
  ring

theorem part_eq (K : Kernel 2) (Δ : ℝ) (a : Sheet) :
    part K Δ a Complex.re = a.mass Δ • cosine K Δ a.z a.q := by
  rw [part,cosine,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [basis,vector_eq_state,smul_comm]
  rfl

theorem signed_conjugate (K : Kernel 2) (Δ : ℝ) (a : Sheet) :
    signed K Δ a.conjugate =
      WithLp.toLp 2 (part K Δ a Complex.re,-part K Δ a Complex.im) := by
  simp only [signed,part,Sheet.conjugate,Sheet.word,reverse_product,Complex.conj_re,
    Complex.conj_im,neg_smul,Finset.sum_neg_distrib]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
