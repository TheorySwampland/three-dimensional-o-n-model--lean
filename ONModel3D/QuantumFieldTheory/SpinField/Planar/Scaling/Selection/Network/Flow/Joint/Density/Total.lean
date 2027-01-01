module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus

/-! Construct the annular integral from a real basis and read it in any scalar direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open MeasureTheory Module
open QFTInfra.Foundation (Point)
open scoped Classical

namespace Annulus

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ) (N : Tuning κ) (Z : Family → J) (I : Family → Point 2 → J)
    (q e m : J)

variable {E : Set (Point 2)} {f : Point 2 → J} {v w : J}

theorem Total.unique (h : Total E f v) (g : Total E f w) : v = w := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro μ
  rw [map_sub,(h μ).2,(g μ).2,sub_self]

theorem Total.eq (h : Total E f v) : total E f = v := by
  have he : ∃ w, Total E f w := ⟨v,h⟩
  rw [total,dite_eq_left he]
  exact he.choose_spec.unique h

theorem total_spec [FiniteDimensional ℝ J]
    (h : ∀ μ : Dual ℝ J, IntegrableOn (fun y => μ (f y)) E) :
    Total E f (total E f) := by
  let b := finBasis ℝ J
  let v : J := ∑ i, (∫ y in E, b.coord i (f y)) • b i
  have hv : Total E f v := by
    intro μ
    refine ⟨h μ,?_⟩
    have he : (fun y => μ (f y)) = fun y => ∑ i, b.coord i (f y) * μ (b i) := by
      funext y
      have hb := congrArg μ (b.sum_repr (f y))
      simp only [map_sum,map_smul,← Basis.coord_apply,smul_eq_mul] at hb
      exact hb.symm
    rw [he,integral_finsetSum _ (fun i _ => (h (b.coord i)).mul_const _)]
    simp only [v,map_sum,map_smul,smul_eq_mul,integral_mul_const]
  rw [hv.eq]
  exact hv

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
