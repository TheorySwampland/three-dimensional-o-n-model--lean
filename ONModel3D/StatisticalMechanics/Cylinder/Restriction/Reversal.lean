module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Density
public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Inverse
import Mathlib.Tactic

/-! Inverse symmetry of the coefficients of a stabilizer-equivariant
operator. Reversal uniquely determines its partner and reverses
order under multiplication. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d}
  {A B C D : Module.End ℂ (Carrier d)}

def Central (R : Action N d) (A : Module.End ℂ (Carrier d)) : Prop :=
  ∀ u : H N, A * R u.val = R u.val * A

theorem Central.mul (hA : Central R A) (hB : Central R B) : Central R (A * B) := by
  intro u
  rw [mul_assoc, hB u, ← mul_assoc, hA u, mul_assoc]

def Reversal (R : Action N d) (A B : Module.End ℂ (Carrier d)) : Prop :=
  ∀ g, LinearMap.trace ℂ _ (A * R g) = LinearMap.trace ℂ _ (B * R g⁻¹)

theorem Central.reversal (h : Central R A) : Reversal R A A := by
  intro g
  obtain ⟨u,hu⟩ := inverse g
  rw [← hu, map_mul R, map_mul R, ← mul_assoc A, ← mul_assoc A, h u,
    LinearMap.trace_mul_cycle ℂ _ _ (R u.val⁻¹), ← mul_assoc, ← map_mul R, inv_mul_cancel,
    map_one R, one_mul]

theorem Reversal.unique (hR : IsType R) (h : Reversal R A B) (h' : Reversal R A C) :
    B = C := by
  refine trace_ext hR fun g => ?_
  simpa only [inv_inv] using (h g⁻¹).symm.trans (h' g⁻¹)

theorem Reversal.right (h : Reversal R A B) (a : GroupO N) :
    Reversal R (A * R a) (R a⁻¹ * B) := by
  intro g
  rw [mul_assoc, ← map_mul R, h (a*g), mul_inv_rev, map_mul R,
    LinearMap.trace_mul_cycle' ℂ B, ← mul_assoc]

theorem Reversal.add (h : Reversal R A B) (h' : Reversal R C D) :
    Reversal R (A + C) (B + D) := by
  intro g
  rw [add_mul, add_mul, map_add, map_add, h g, h' g]

theorem Reversal.smul (h : Reversal R A B) (c : ℂ) : Reversal R (c • A) (c • B) := by
  intro g
  rw [smul_mul_assoc, smul_mul_assoc, map_smul, map_smul, h g]

theorem reversal_one (R : Action N d) : Reversal R 1 1 :=
  Central.reversal (fun u => by rw [one_mul,mul_one])

theorem reversal_group (R : Action N d) (g : GroupO N) : Reversal R (R g) (R g⁻¹) := by
  simpa only [one_mul,mul_one] using (reversal_one R).right g

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
