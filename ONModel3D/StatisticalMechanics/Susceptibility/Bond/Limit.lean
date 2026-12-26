module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Split
public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Test

/-! Apply the signed partition bound in finite free boxes and pass to a fixed negative source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond

open MeasureTheory Finset QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance spread)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
  {g : Bridge.Graph I E} {f q : I → ℝ}

open Filter
open scoped Topology
open PhaseDiagram (spinTwoPoint)
variable {β : ℝ} {u w : Site → ℝ} {S Λ : Finset Site}

theorem finite (hβ : 0 ≤ β) (hS : S ⊆ Λ) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    ∃ D E : Finset Site, Disjoint D E ∧ test S (u-w) (freeResponse hβ Λ) ≤
      test S u (freeResponse hβ D) + test S w (freeResponse hβ E) := by
  have pos {g : Site → ℝ} (hg : 0 ≤ g) : 0 ≤ localize S Λ g := by
    intro x
    change 0 ≤ localize _ _ _ _
    unfold localize
    split
    · exact hg _
    exact le_rfl
  have he : localize S Λ u - localize S Λ w = localize S Λ (u-w) := by
    ext x
    simp only [Pi.sub_apply, localize]
    split <;> simp
  obtain ⟨D,hD⟩ := Bond.split (freeGraph hβ Λ) (pos hu) (pos hw)
  refine ⟨region D,region Dᶜ,disjoint_region D,?_⟩
  have h (x y : ↥Λ) : response (freeGraph hβ Λ) 1 x y = freeResponse hβ Λ x.val y.val :=
    by rw [freeResponse,dite_eq_left ⟨x.property,y.property⟩]
  rwa [he,variance_localize hS hβ 1 _ h, variance_localize hS hβ _ _ (response_region hβ D),
    variance_localize hS hβ _ _ (response_region hβ Dᶜ)] at hD

theorem limit (hβ : 0 ≤ β) (S : Finset Site) (f : Site → ℝ) :
    Tendsto (fun n => test S f (freeResponse hβ (box n))) atTop
      (𝓝 (test S f (fun x y => spinTwoPoint (PhaseDiagram.XY.freeState β) (y-x)))) := by
  exact tendsto_finsetSum _ fun x _ => tendsto_const_nhds.mul <|
    tendsto_finsetSum _ fun y _ => tendsto_const_nhds.mul
      (tendsto_freeResponse hβ eventually_subset_box x y)

/-- It is enough to bound the sum of two nonnegative tests on all disjoint
pairs of induced subgraphs. The limit is taken only on the signed side. -/
theorem dominate (hβ : 0 ≤ β) (hu : 0 ≤ u) (hw : 0 ≤ w) {C : ℝ}
    (h : ∀ D E : Finset Site, Disjoint D E →
      test S u (freeResponse hβ D) + test S w (freeResponse hβ E) ≤ C) :
    test S (u-w) (fun x y => spinTwoPoint (PhaseDiagram.XY.freeState β) (y-x)) ≤ C := by
  refine le_of_tendsto (limit hβ S _) ?_
  filter_upwards [eventually_subset_box S] with n hn
  obtain ⟨D,E,hd,he⟩ := finite hβ hn hu hw
  exact he.trans (h D E hd)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Bond
end
