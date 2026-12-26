module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Local

/-! Each leg uses one spin and the dose uses only its finite support.
The two signs need not have the same number of occurrences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free

open scoped ComplexConjugate

variable {A : Set Site} {v : Dose} {P N : Legs}

/-- Only the sites carrying a nonzero dose enter the exponential. -/
theorem tilt_local (hv : (v.support : Set Site) ⊆ A) :
    Reflect.Local A (fun z => (tilt v (angles z) : ℂ)) := by
  refine Reflect.Local.of_finite v.support.finite_toSet hv
    (Complex.continuous_ofReal.comp ((continuous_tilt v).comp continuous_angles)) ?_
  intro z w h₁ h₂
  have he (x : Site) (hx : x ∈ v.support) : overlap (angles z) x = overlap (angles w) x := by
    simp only [overlap, angles, h₁ hx, h₂ hx]
  unfold tilt action
  exact congrArg (fun t => (Real.exp t : ℂ))
    (Finset.sum_congr rfl fun x hx => congrArg (v x * ·) (he x hx))

private theorem legs_local (hP : ∀ a ∈ P, a.2 ∈ A) :
    Reflect.Local A (fun z => (P.map (spin (angles z))).prod) := by
  induction P with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact Reflect.Local.const _
  | cons x P ih =>
    have hx : Reflect.Local A (fun z => spin (angles z) x) := by
      refine Reflect.Local.of_finite (Set.finite_singleton x.2)
        (Set.singleton_subset_iff.mpr (hP _ List.mem_cons_self))
        ((continuous_spin x).comp continuous_angles) ?_
      intro z w h₁ h₂
      have h₁' := h₁ (Set.mem_singleton x.2)
      have h₂' := h₂ (Set.mem_singleton x.2)
      rcases x with ⟨(_|_),x⟩ <;> simp [spin, angles, h₁', h₂']
    exact hx.mul (ih fun a ha => hP a (List.mem_cons_of_mem _ ha))

theorem product_local (hP : ∀ a ∈ P, a.2 ∈ A) (hN : ∀ a ∈ N, a.2 ∈ A) :
    Reflect.Local A (fun z => product z P N) :=
  (legs_local hP).mul (legs_local hN).conj

theorem test_local (hv : (v.support : Set Site) ⊆ A)
    (hP : ∀ a ∈ P, a.2 ∈ A) (hN : ∀ a ∈ N, a.2 ∈ A) :
    Reflect.Local A (test v P N) :=
  (product_local hP hN).mul (tilt_local hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free
