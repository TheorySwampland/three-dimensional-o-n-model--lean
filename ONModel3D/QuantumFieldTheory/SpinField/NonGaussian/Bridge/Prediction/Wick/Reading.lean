module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick.Phase

/-! The three readings of the squared holomorphic norm. The
distinguished phase controls its logarithmic mixed derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick

open scoped ComplexConjugate
variable {I : Type} [DecidableEq I] [Fintype I]

def value (S : Finset I) (x : Pair I) := (x (S,S)).re

def slope (S : Finset I) (d : I → ℂ) (x : Pair I) := value S (second d x)

def mixed (S : Finset I) (d e : I → ℂ) (x : Pair I) :=
  value S (first (fun i => conj (d i)) (second e x)) + value S (second d (second e x))

def charge (C : I → I → ℝ) (d e : I → ℂ) (S : Finset I) (x : Pair I) :=
  paths C (modulus d) (modulus e) (fun T => value T x) S

def pin (S : Finset I) (d : I → ℂ) (a : ℝ) : Pair I →ₗ[ℂ] ℂ where
  toFun x := second d x (S,S) - (a:ℂ) * x (S,S)
  map_add' x y := by simp only [map_add,Pi.add_apply,mul_add]; ring
  map_smul' b x := by
    simp only [map_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

def gap (C : I → I → ℝ) (d e : I → ℂ) (S : Finset I) (a : ℝ) (x : Pair I) :=
  mixed S d e x - 2*a * slope S e x - charge C d e S x

variable {S : Finset I} {C : I → I → ℝ} {d e : I → ℂ} {a : ℝ} {x y : Pair I}

omit [DecidableEq I] [Fintype I] in
theorem value_blend (S : Finset I) (x y : Pair I) :
    value S (blend x y) = (value S x + value S y)/2 := by
  simp [value,blend,Complex.mul_re,Complex.inv_re,Complex.inv_im]
  ring

omit [DecidableEq I] in
theorem op_blend (A : Operator I) (x y : Pair I) :
    A (blend x y) = blend (A x) (A y) := by rw [blend,blend,map_smul,map_add]

theorem gap_blend (C : I → I → ℝ) (d e : I → ℂ) (S : Finset I) (a : ℝ) (x y : Pair I) :
    gap C d e S a (blend x y) = (gap C d e S a x + gap C d e S a y)/2 := by
  simp only [gap,mixed,slope,charge,op_blend,value_blend,paths_avg]
  ring

theorem pin_re (S : Finset I) (d : I → ℂ) (a : ℝ) (x : Pair I) :
    (pin S d a x).re = slope S d x - a * value S x := by
  change (second d x (S,S) - (a:ℂ) * x (S,S)).re = _
  simp [slope,value]

omit [DecidableEq I] [Fintype I] in
theorem value_pair (S : Finset I) (z : Vec I) :
    value S (pair z z) = diagonal z S := by
  rw [value,pair,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq,diagonal]

theorem leaf (p : Branch I) {r : ℝ} (hr : 0 < r) (hc : ∀ i j, ‖p.Q i j‖ ≤ C i j)
    (e : I → ℂ) (h : (pin S d a (pair p.z p.z)).re = 0) :
    gap C d e S a (pair p.z p.z) ≤ fee C d e S * (p.energy r / r) := by
  change (second d (pair p.z p.z) (S,S) - (a:ℂ) * (pair p.z p.z) (S,S)).re = 0 at h
  rw [second_pair] at h
  have hu := phase_bound (P := p.z S) (U := diff d p.z S) (a := a)
    (V := diff e p.z S) (W := diff d (diff e p.z) S) h
  have hv := hu.trans (p.determinant_bound hr hc d e S)
  rw [Complex.sub_re,Complex.add_re,show ∀ u : ℂ, (↑(2*a:ℝ)*u).re = 2*a*u.re by intro u; simp] at hv
  rw [gap,sub_le_iff_le_add']
  simp only [mixed,slope,charge,second_pair,first_pair,value_pair]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Wick
end
