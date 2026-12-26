module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Reversal
import Mathlib.Tactic

/-! The commutant of the stabilizer is commutative. The argument
is the finite-dimensional operator form of the convolution proof
in the oscillator manuscript. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d}
  {A B C D : Module.End ℂ (Carrier d)}

theorem Reversal.exists_mul (hR : IsType R) (h : Reversal R A B)
    (C : Module.End ℂ (Carrier d)) :
    ∃ D, Reversal R C D ∧ Reversal R (A * C) (D * B) := by
  refine end_induction hR (fun C => ∃ D, Reversal R C D ∧ Reversal R (A * C) (D * B))
    ?_ ?_ ?_ C
  · refine ⟨0,fun _ => ?_,fun _ => ?_⟩ <;> simp
  · rintro X Y ⟨U,hx,hu⟩ ⟨V,hy,hv⟩
    refine ⟨U + V,hx.add hy,?_⟩
    rw [mul_add, add_mul]
    exact hu.add hv
  · intro g c
    refine ⟨c • R g⁻¹,(reversal_group R g).smul c,?_⟩
    rw [mul_smul_comm, smul_mul_assoc]
    exact (h.right g).smul c

theorem Reversal.mul (hR : IsType R) (h : Reversal R A B) (h' : Reversal R C D) :
    Reversal R (A * C) (D * B) := by
  obtain ⟨D',he,hm⟩ := h.exists_mul hR C
  rwa [h'.unique hR he]

theorem Central.commute (hR : IsType R) (ha : Central R A) (hb : Central R B) : A * B = B * A :=
  (ha.mul hb).reversal.unique hR (ha.reversal.mul hR hb.reversal)

theorem commutative (hR : IsType R)
    (ha : ∀ u : H N, ∀ x, A (R u.val x) = R u.val (A x))
    (hb : ∀ u : H N, ∀ x, B (R u.val x) = R u.val (B x)) :
    A * B = B * A :=
  Central.commute hR (fun u => LinearMap.ext (ha u)) (fun u => LinearMap.ext (hb u))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
