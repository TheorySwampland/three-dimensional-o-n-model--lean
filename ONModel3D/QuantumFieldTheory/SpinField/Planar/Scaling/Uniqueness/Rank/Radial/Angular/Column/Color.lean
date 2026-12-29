module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Column.Color.Definition

/-! Opposite charges on the inserted pair yield the sum over its two
equal-color assignments. The incoming conjugate cancels the mixed terms. -/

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

variable {K : Kernel 2} {Δ s : ℝ}

private theorem dipole_real (l : Spin.Color 2) :
    (product ![true,false] l).re = if l 0 = l 1 then 1 else 0 := by
  simp only [Thermal.Dose.Neutral.Fourier.product,Fin.prod_univ_two]
  generalize l 0 = i
  generalize l 1 = j
  fin_cases i <;> fin_cases j <;> simp [leg]

theorem Profile.colors (r : Profile K Δ) {p : Location} (h : Place s (two p)) (a : Sheet) :
    r.point s p (a.value K Δ) = pairBasis K Δ h a 0 + pairBasis K Δ h a 1 := by
  rw [point,r.insert_eq _ _ h,Action.acts]
  let P := h.slice ![true,false]
  let V := fun l : Spin.Color (2+a.n) => basis (magneticExtension K) Δ ((P.push a).word l)
  have hu (i : Spin.Color 2) (l : Spin.Color a.n) :
      (1/2 : ℝ) •
        ((product (P.push a).q (Fin.append i l)).re • V (Fin.append i l) +
          (product (P.push a.conjugate).q (Fin.append i l)).re • V (Fin.append i l)) =
        ((product ![true,false] i).re * (product a.q l).re) • V (Fin.append i l) := by
    change (1/2 : ℝ) •
      ((product (Fin.append ![true,false] a.q) (Fin.append i l)).re • _ +
      (product (Fin.append ![true,false] (fun j => !(a.q j))) (Fin.append i l)).re • _) = _
    rw [join_product,join_product,reverse_product,← add_smul,smul_smul]
    simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    congr 1
    ring
  let F := fun i : Spin.Color 2 => ∑ l : Spin.Color a.n,
    ((product ![true,false] i).re * (product a.q l).re) • V (Fin.append i l)
  have he : (1/2 : ℝ) • ((P.push a).value K Δ + (P.push a.conjugate).value K Δ) =
      ∑ i, F i := by
    rw [Sheet.value,Sheet.value,part,part]
    change (1/2 : ℝ) • ((∑ l : Spin.Color (2+a.n), (product (P.push a).q l).re • V l) +
      ∑ l : Spin.Color (2+a.n), (product (P.push a.conjugate).q l).re • V l) = _
    rw [← Finset.sum_add_distrib,Finset.smul_sum,
      ← Equiv.sum_comp (Fin.appendEquiv (α := Fin 2) 2 a.n),Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => hu i l
  rw [he,← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm F,Fintype.sum_prod_type]
  change (∑ i, ∑ j, F ![i,j]) = _
  simp only [F,dipole_real]
  simp [Fin.sum_univ_two,pairBasis,pairWord,V,P]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
