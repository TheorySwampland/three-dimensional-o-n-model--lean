module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local.Degree.Word

/-! The cross product at order n has 2n+1 moving slots in each
summand. Consequently its highest possible coefficient is the same
discrepancy evaluated at the increment alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local

open Critical

theorem discrepancy_top {μ η : FieldLaw 2} (hm : RegularLaw μ) (hn : RegularLaw η)
    (T : RealTest →ₗ[ℝ] RealTest) (A B : Source) (n : ℕ) (f : RealTest) :
    TopTerm (fun t : ℝ => discrepancy μ η T (A + t • B) n f)
      (2*n+1) (discrepancy μ η T B n f) := by
  simp only [discrepancy,cross,map_source]
  refine TopTerm.sum ?_
  intro i hi
  have hd : 2*i + (2*(n-i)+1) = 2*n+1 := by
    have := Finset.mem_range.mp hi
    omega
  have h := ((coefficient_top hn (T ∘ A) (T ∘ B) i).mul (marked_top hm A B (n-i) f)).sub
    ((coefficient_top hm A B i).mul (marked_top hn (T ∘ A) (T ∘ B) (n-i) (T f)))
  rwa [hd] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Local
