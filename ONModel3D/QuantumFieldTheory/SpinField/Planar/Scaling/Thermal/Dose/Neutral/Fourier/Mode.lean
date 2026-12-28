module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Tensor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Circle

/-! The circular basis diagonalizes the real two-component
rotation on every leg. A tensor coefficient of nonzero total
charge therefore vanishes for an invariant tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open StatisticalMechanics.PhaseDiagram
open Uniqueness.Rank.Radial
open scoped ComplexConjugate

variable {m : ℕ} {c : Spin.Color m → ℝ}

def sign (b : Bool) : ℤ := if b then 1 else -1

def charge (q : Fin m → Bool) : ℤ := ∑ j, sign (q j)

def leg (b : Bool) (i : Fin 2) : ℂ := if i = 0 then 1 else if b then Complex.I else -Complex.I

def product (q : Fin m → Bool) (l : Spin.Color m) : ℂ := ∏ i, leg (q i) (l i)

def amplitude (c : Spin.Color m → ℝ) (q : Fin m → Bool) : ℂ :=
  ∑ i, (c i : ℂ) * product q i

private theorem coord (v : SpinSpace 2) :
    XY.complexCoord v = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I := by
  have h := (congrArg (fun w : SpinSpace 2 => w.ofLp)
    (XY.complexCoord.symm_apply_apply v).symm).trans
      (Complex.orthonormalBasisOneI_repr_apply (XY.complexCoord v))
  have h₀ : v 0 = (XY.complexCoord v).re := congrFun h 0
  have h₁ : v 1 = (XY.complexCoord v).im := congrFun h 1
  rw [h₀,h₁,Complex.re_add_im]

private theorem basic (i : Fin 2) :
    XY.complexCoord (EuclideanSpace.single i 1) = leg true i := by
  rw [coord]
  fin_cases i
  · erw [PiLp.single_eq_same,PiLp.single_eq_of_ne 2 (by decide : (1:Fin 2) ≠ 0)]
    simp [leg]
  · erw [PiLp.single_eq_of_ne 2 (by decide : (0:Fin 2) ≠ 1),PiLp.single_eq_same]
    simp [leg]

private theorem single (b : Bool) (i : Fin 2) (z : Circle) :
    ∑ j : Fin 2, ((XY.spinMul z (EuclideanSpace.single i 1) j : ℝ) : ℂ) * leg b j =
      ((z ^ sign b : Circle) : ℂ) * leg b i := by
  let v : SpinSpace 2 := EuclideanSpace.single i 1
  have he : XY.complexCoord (XY.spinMul z v) = (z : ℂ) * XY.complexCoord v :=
    XY.complexCoord.apply_symm_apply (XY.phaseMul z (XY.complexCoord v))
  rw [show XY.complexCoord v = leg true i from basic i,coord] at he
  rw [Fin.sum_univ_two]
  cases b
  · have hc := congrArg (conj : ℂ → ℂ) he
    rw [show sign false = -1 from rfl,zpow_neg_one,Circle.coe_inv_eq_conj]
    simpa [v,leg,apply_ite (conj : ℂ → ℂ)] using! hc
  · simpa [v,leg,sign] using! he

private theorem phases (q : Fin m → Bool) (s : Finset (Fin m)) (z : Circle) :
    ∏ i ∈ s, ((z ^ sign (q i) : Circle) : ℂ) =
      ((z ^ ∑ i ∈ s, sign (q i) : Circle) : ℂ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,zpow_add,Circle.coe_mul]

theorem multiply (q : Fin m → Bool) (i : Spin.Color m) (z : Circle) :
    ∑ j, (Spin.coefficient (XY.spinMul z) i j : ℂ) * product q j =
      ((z ^ charge q : Circle) : ℂ) * product q i := by
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin 2)))
    (fun k j => ((XY.spinMul z (EuclideanSpace.single (i k) 1) j : ℝ) : ℂ) * leg (q k) j)
  rw [Fintype.piFinset_univ] at h
  simp only [single,Finset.prod_mul_distrib] at h
  simp only [Spin.coefficient,Complex.ofReal_prod,product]
  rw [← h,charge,phases]

theorem zero (hc : Spin.Invariant c) {q : Fin m → Bool} (hq : charge q ≠ 0) :
    amplitude c q = 0 := by
  let z := Circle.exp (Real.pi / (charge q : ℝ))
  have hn : (charge q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have h : amplitude c q = ((z ^ charge q : Circle) : ℂ) * amplitude c q := by
    rw [amplitude,Finset.mul_sum]
    conv_lhs =>
      enter [2,j,1,1]
      rw [← hc.column (XY.spinMul z) j]
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum,multiply,mul_left_comm]
  by_contra hh
  have he : z ^ charge q = (1 : Circle) :=
    Circle.ext (mul_right_cancel₀ hh (h.symm.trans (one_mul _).symm))
  rw [show z = Circle.exp _ from rfl,← Circle.exp_intCast_mul,mul_div_cancel₀ _ hn] at he
  exact Circle.exp_pi_ne_one he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
