module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Bare

/-! The two cutoffs are compared before averaging over the internal and
cubic groups. We pay a fixed price for this averaging in both moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

variable {ν : Grid.Law} {r s : ℕ} {X Y : Observable} {B : ℝ}

theorem widen_control (h : Grid.Controlled ν r B X) (hr : r ≤ s) :
    Grid.Controlled ν s B X := by
  refine ⟨h.nonneg, h.bounded, dependsOn_box_mono hr h.support, fun μ hμ => h.moment μ ?_⟩
  rcases hμ with hμ | ⟨k,hk,rfl⟩
  · exact Or.inl hμ
  · exact Or.inr ⟨k,hr.trans hk,rfl⟩

theorem sub_control (hx : Grid.Controlled ν r B X) (hy : Grid.Controlled ν r B Y) :
    Grid.Controlled ν r (2 * B) (X - Y) := by
  let F : Bool → Observable := fun b => if b then X else fun σ => (-1 : ℝ) * Y σ
  have hF : ∀ b, Grid.Controlled ν r B (F b) := by
    rintro (_ | _)
    · simpa only [abs_neg, abs_one, one_mul,F,Bool.false_eq_true,ite_false] using hy.mul (-1)
    · exact hx
  have hs := Grid.Controlled.sum F hx.nonneg hF
  simp only [Fintype.card_bool,Nat.cast_ofNat,Fintype.sum_bool,F,ite_true,
    Bool.false_eq_true,ite_false,neg_one_mul,← sub_eq_add_neg] at hs
  exact hs

/-- A common second-moment coefficient, independent of the component. -/
def cubicFactor : ℝ := Fintype.card CubeAction * projectionFactor

theorem cubicFactor_nonneg : 0 ≤ cubicFactor :=
  mul_nonneg (Nat.cast_nonneg _) projectionFactor_pos.le

theorem project_control (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (h : Grid.Controlled ν r B X) :
    Grid.Controlled ν r (cubicFactor * B) (project p (internalAverage X)) := by
  let F (g : CubeAction) : Observable := fun σ =>
    cellWeight p g * internalAverage X (σ ∘ permuteCell g)
  have hF (g : CubeAction) : Grid.Controlled ν r (projectionFactor * B) (F g) := by
    have hle : |cellWeight p g| ≤ projectCost p :=
      Finset.single_le_sum (f := fun k => |cellWeight p k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ g)
    exact ((h.internal hν).comp hν g.1 g.2).mul_le (hle.trans (projectCost_le p))
  rw [show project p (internalAverage X) = fun σ => ∑ g, F g σ from
    funext (project_cell_formula p _),cubicFactor,mul_assoc]
  exact Grid.Controlled.sum F (mul_nonneg projectionFactor_pos.le h.nonneg) hF

theorem project_first (hν : IsFreeBoundaryState betaChi ν) (p : Part)
    (h : Grid.Controlled ν r B X) :
    (∫ σ, |project p (internalAverage X) σ| ∂ν.toMeasure) ≤
      projectionFactor * ∫ σ, |X σ| ∂ν.toMeasure := by
  have hμ : Grid.Input ν r ν := Or.inl rfl
  have hi : (∫ σ, |internalAverage X σ| ∂ν.toMeasure) ≤ ∫ σ, |X σ| ∂ν.toMeasure := by
    have hd : DependsOn (fun σ => |X σ|) (box r : Set Site) :=
      fun _ _ e => congrArg abs (h.support e)
    rw [← hμ.average hν h.bounded.abs hd]
    exact integral_mono (h.bounded.internalAverage.abs.integrable _)
      (h.bounded.abs.internalAverage.integrable _) fun _ => abs_integral_le_integral_abs
  let F (g : CubeAction) : Observable :=
    fun σ => cellWeight p g * internalAverage X (σ ∘ permuteCell g)
  have hF (g : CubeAction) (_ : g ∈ Finset.univ) :
      Integrable (fun σ => |F g σ|) ν.toMeasure :=
    (((h.bounded.internalAverage.reindex (permuteCell g)).integrable ν).const_mul _).abs
  refine (integral_mono ((project_control hν p h).bounded.abs.integrable ν)
    (integrable_finsetSum _ hF) ?_).trans ?_
  · intro σ
    change |project p (internalAverage X) σ| ≤ ∑ i, |F i σ|
    rw [project_cell_formula]
    exact Finset.abs_sum_le_sum_abs _ _
  rw [integral_finsetSum _ hF]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (projectCost_le p)
    (integral_nonneg fun _ => abs_nonneg _))
  rw [projectCost,Finset.sum_mul]
  refine Finset.sum_le_sum fun g _ => ?_
  simp only [F,abs_mul,integral_const_mul]
  exact mul_le_mul_of_nonneg_left
    ((integral_signedPermutation (hμ.cubic hν) g.1 g.2 h.bounded.internalAverage.abs.1).le.trans hi)
    (abs_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
