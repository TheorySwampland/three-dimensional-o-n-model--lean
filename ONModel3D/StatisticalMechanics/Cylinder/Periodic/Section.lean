module

public import ONModel3D.StatisticalMechanics.Cylinder.Periodic.Definition
import Mathlib.Tactic

/-! Reindex the prism as a sequence of square layers. The homogeneous
field statistic and the horizontal interaction both respect this order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic

open MeasureTheory PhaseDiagram FixedCenter
open FixedCenter.Large (prismMap)
open QuantumFieldTheory.SpinField.Critical.Activation (total)
open scoped InnerProductSpace

variable {N L : ℕ+} {n : ℕ}

def layers (σ : T n L → Spin N) (j : ZMod n) : Layer N L := slice j σ

theorem continuous_layers (N L : ℕ+) (n : ℕ) :
    Continuous (layers (N := N) (L := L) (n := n)) :=
  continuous_pi (continuous_slice N L)

variable [NeZero n]

theorem integral_layers (F : (ZMod n → Layer N L) → ℂ) :
    (∫ σ : T n L → Spin N, F (layers σ) ∂spinProduct N (T n L)) =
      ∫ s, F s ∂Measure.pi (fun _ : ZMod n => Vacuum.law N L) := by
  let e := Equiv.prodCongr (Equiv.refl (ZMod n)) (finTwoArrowEquiv (ZMod L.val))
  have h := Large.Cylinder.integral_reindex e (fun σ => F (Function.curry σ))
  exact h.trans (Large.Cylinder.integral_curry F)

theorem total_layers (i : Fin N) (σ : T n L → Spin N) :
    total i σ = ∑ j, ∑ x, (layers σ j x).val i := by
  rw [total,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (Equiv.sum_comp (finTwoArrowEquiv (ZMod L.val))
    (fun x => (σ (j,x)).val i)).symm

omit [NeZero n] in
theorem section_eq (β : ℝ) (j : ZMod n) (σ : T n L → Spin N) :
    Large.Charge.sectionPotential N β L.val (fun x => σ (j,x)) =
      β * horizontal (layers σ j) := by
  rw [Large.Charge.sectionPotential, Large.Charge.bondPotential_apply, horizontal,
    Fintype.sum_prod_type]
  congr 1
  symm
  refine Fintype.sum_equiv (finTwoArrowEquiv (ZMod L.val)) _ _ fun x => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : ((x + Pi.single i 1 : Square L) 0,(x + Pi.single i 1 : Square L) 1) =
      Large.Charge.sectionTarget L.val ((x 0,x 1),i) := by
    fin_cases i <;> simp [Large.Charge.sectionTarget]
  change ⟪(σ (j,x 0,x 1)).val,(σ (j,(x + Pi.single i 1 : Square L) 0,(x + Pi.single i 1 : Square L) 1)).val⟫_ℝ = _
  rw [he]
  rfl

def vertical (s t : Layer N L) : ℝ := ∑ x, ⟪(s x).val, (t x).val⟫_ℝ

theorem action_layers (β : ℝ) (σ : T n L → Spin N) :
    Large.action β (prismMap n L.val) σ =
      ∑ j, (β * vertical (layers σ j) (layers σ (j+1)) + β * horizontal (layers σ j)) := by
  rw [Large.Charge.action_prism]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [section_eq]
  congr 2
  exact (Equiv.sum_comp (finTwoArrowEquiv (ZMod L.val))
    (fun x => ⟪(σ (j,x)).val,(σ (j+1,x)).val⟫_ℝ)).symm

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Periodic
end
