module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror.Windows

/-! The limiting moments as functions of the number of chains. The arguments are the variance, the two mean times and the mean product of the times. Along a line of coefficients they are polynomials of the expected degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

variable {P : Type} [Fintype P] {V X Y T : P → P → ℝ}

def single (k : ℕ) (v x : ℝ) := (k:ℝ) * v^(k-1) * x
def double (R : ℝ) (k : ℕ) (v x y z : ℝ) :=
  R * v^k + k * v^(k-1) * z + k * (k-1) * v^(k-2) * (x*y)

theorem quad_smul (Θ : P → P → ℝ) (c : ℝ) (t : P → ℝ) :
    quad Θ (fun p => c * t p) = c^2 * quad Θ t := by
  simp only [quad,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

theorem quad_poly (Θ : P → P → ℝ) (d : P → ℝ) : Poly 2 (fun x => quad Θ (fun p => d p + x)) := by
  refine Poly.sum _ fun p _ => Poly.sum _ fun q _ => ?_
  have h := ((Poly.line (d p) 1).mul (Poly.line (d q) 1)).mul (Poly.const (Θ p q))
  simpa only [mul_one] using h

theorem single_poly (k : ℕ) (d : P → ℝ) :
    Poly (2*k) (fun x => single k (quad V fun p => d p + x) (quad X fun p => d p + x)) := by
  rcases k with _ | k
  · simpa [single] using (Poly.const 0)
  have h := ((Poly.const ((k+1:ℕ):ℝ)).mul ((quad_poly V d).pow k)).mul (quad_poly X d)
  exact h.mono (by omega)

theorem double_poly (R : ℝ) (k : ℕ) (d : P → ℝ) :
    Poly (2*k) (fun x => double R k (quad V fun p => d p + x) (quad X fun p => d p + x)
      (quad Y fun p => d p + x) (quad T fun p => d p + x)) := by
  have h₀ := (Poly.const R).mul ((quad_poly V d).pow k)
  have h₁ := single_poly (V := V) (X := T) k d
  have h₂ : Poly (2*k) (fun x => (k:ℝ) * (k-1) * (quad V fun p => d p + x)^(k-2) *
      ((quad X fun p => d p + x) * quad Y fun p => d p + x)) := by
    rcases k with _ | _ | k
    · simpa using (Poly.const 0)
    · simpa using (Poly.const 0).mono (Nat.zero_le _)
    have h := ((Poly.const (((k+2:ℕ):ℝ) * ((k+2:ℕ)-1))).mul ((quad_poly V d).pow k)).mul
      ((quad_poly X d).mul (quad_poly Y d))
    exact h.mono (by omega)
  exact ((h₀.mono (by omega)).add h₁).add h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
