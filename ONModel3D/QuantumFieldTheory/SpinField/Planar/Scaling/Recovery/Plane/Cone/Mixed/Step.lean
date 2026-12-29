module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Mixed.Stencil
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Refine one scale by replacing a fine difference with a coarse one or a second fine difference. The integer measure decreases in either case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed

private theorem combine {x y z K : ℝ} (d m n j : ℕ) (he : 2*x = y+z)
    (hy : |y| ≤ K*weight d m n (j+1)) (hz : |z| ≤ K*weight d m (n+1) j) :
    |x| ≤ K*weight d m n j := by
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  calc
    _ = |2*x| := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    _ ≤ |y| + |z| := by rw [he]; exact abs_add_le _ _
    _ ≤ _ := by
      have h := add_le_add hy hz
      rw [← mul_add,weight_split,mul_left_comm] at h
      exact h

variable (f : ℕ → ℕ → ℝ) (i j h m d : ℕ) (K : ℝ)

/-- One step propagates the weighted bound from the doubled lattice
and the two pure boundary orders. -/
theorem refine_step
    (hc : ∀ a b : ℕ, m ≤ a+b → a ≤ 2*m → b ≤ 2*m →
      |value (2*h) a 0 b 0 f i j| ≤ K * weight d m (a+b) (a+b))
    (hpure : ∀ p a q b : ℕ, p+a ≤ 2*m → q+b ≤ 2*m →
      p+a = 2*m ∨ q+b = 2*m →
      |value h p a q b f i j| ≤ K * weight d m (p+a+q+b) (a+b))
    (p a q b : ℕ) (hlo : m ≤ p+a+q+b) (hx : p+a ≤ 2*m) (hy : q+b ≤ 2*m) :
    |value h p a q b f i j| ≤ K * weight d m (p+a+q+b) (a+b) := by
  by_cases he : p+a = 2*m ∨ q+b = 2*m
  · exact hpure p a q b hx hy he
  cases p with
  | succ p =>
    refine combine d m (p+1+a+q+b) (a+b) (value_x h p a q b f i j) ?_ ?_
    · have hr := refine_step hc hpure p (a+1) q b
        (by omega) (by omega) hy
      rwa [show p+(a+1)+q+b = p+1+a+q+b by omega,
        show a+1+b = a+b+1 by omega] at hr
    · have hr := refine_step hc hpure (p+2) a q b
        (by omega) (by omega) hy
      rwa [show p+2+a+q+b = p+1+a+q+b+1 by omega] at hr
  | zero =>
    cases q with
    | zero =>
      rw [value_double,zero_add,Nat.add_zero]
      exact hc a b (by omega) (by omega) (by omega)
    | succ q =>
      refine combine d m (0+a+(q+1)+b) (a+b) (value_y h 0 a q b f i j) ?_ ?_
      · have hr := refine_step hc hpure 0 a q (b+1)
          (by omega) hx (by omega)
        rwa [show 0+a+q+(b+1) = 0+a+(q+1)+b by omega,
          show a+(b+1) = a+b+1 by omega] at hr
      · have hr := refine_step hc hpure 0 a (q+2) b
          (by omega) hx (by omega)
        rwa [show 0+a+(q+2)+b = 0+a+(q+1)+b+1 by omega] at hr
termination_by 2 * (4*m - (p+a+q+b)) + p + q
decreasing_by all_goals omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Mixed
end
