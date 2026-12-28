module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Wall.Cube

/-! A cut on any heated row costs the same uniform constant. The deleted
edges lie on the usual boundary, and cross response is monotone in β. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Visible
open Stress.Fixed.Construction.Visible.Wall
open LayerBridge.Twist NonGaussian WallGate
open XY.Current (internalBonds mem_internal)

variable {Ω S T : Finset Site} {p r n i : ℕ} {β C : ℝ}

open Angle

theorem cross (hβ : 0 ≤ β) (hb : β ≤ betaChi) (o : ↥Ω) (hd : Disjoint T S)
    {E : Finset LatticeBond} (hE : E ⊆ internalBonds Ω) (hC : UniformCross Ω T S C)
    (t : ℝ) (ht : 0 < t) :
    Angle.cross (first o) (last o) (Tube.coupling β Ω E)
      (pinField (region Ω S) t) (pinField (region Ω T) t) ≤ C := by
  have hm : Tube.coupling β Ω E ≤ Tube.coupling betaChi Ω E := by
    intro e
    simp only [Tube.coupling]
    split
    · exact hb
    exact le_rfl
  refine le_trans ?_ (Tube.cross_le o hd hE hC t ht)
  rw [pinField_region,pinField_region]
  refine Angle.cross_mono _ _ (Tube.coupling_nonneg hβ _ _) hm
    (supported_nonneg _ _ ht.le) (supported_nonneg _ _ ht.le) le_rfl le_rfl ?_
  intro x
  by_cases hx : x.val ∈ T
  · simp [supported,Finset.disjoint_left.mp hd hx]
  simp [supported,hx]

def Budget (β C : ℝ) : Prop :=
  ∀ r : ℕ, 8 ≤ r → ∀ (Ω : Finset Site) (o : ↥Ω) (D : Finset LatticeBond),
    D ⊆ internalBonds Ω → ∀ A : Finset Site,
      (∀ x ∈ A, 2 * ‖x‖ ≤ r ∨ 2 * (r : ℝ) ≤ ‖x‖) → ∀ a,
        marginal (region Ω A) (Tube.weight β o D) a ≤
          C * marginal (region Ω A) (Tube.weight β o (Cut.edges D r)) a

theorem budget (ht : Current.BoundedTwist) :
    ∃ C ≥ (1:ℝ), ∀ β, 0 ≤ β → β ≤ betaChi → Budget β C := by
  obtain ⟨A,hA⟩ := Cut.response ht
  refine ⟨Real.exp (2*A^2),Real.one_le_exp (by positivity),?_⟩
  intro β hβ hb r hr Ω o D hd S hs a
  have hd' := Cut.boundary_disjoint hr hs
  exact Tube.marginal_upper (region_disjoint hd'.symm) (Tube.coupling_nonneg hβ _ _)
    (Tube.coupling_mono hβ (Cut.edges_subset D r))
    (Tube.coupling_cut o (Cut.edges_subset D r) hd (Cut.ends (by omega)))
    (cross hβ hb o hd' ((Cut.edges_subset D r).trans hd) (hA _ hr Ω S hs)) a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wall
end
