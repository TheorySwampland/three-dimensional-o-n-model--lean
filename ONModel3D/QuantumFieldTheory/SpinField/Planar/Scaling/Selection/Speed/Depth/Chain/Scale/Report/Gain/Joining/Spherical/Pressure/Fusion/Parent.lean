module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion.Charge

/-! At a parent root count the child charges only for cells
lying over this particular parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion

open Reference Finset Translation.Vacuum
open Real (exp)
open scoped Classical

variable {I X : Type} {G : Gas I} {S : Finset I}
    {U : I → Finset X} {N : X → Finset X}
    {d rank : I → ℕ} {a : I → ℂ} {B : ℝ}

variable {Y : Type} {p : X → Y} {W : I → ℝ} {C D : ℝ}

theorem parent_charge {w : I → ℝ} (hn : ∀ i, 0 ≤ w i)
    (h : ∀ x, ∑ i ∈ S with x ∈ U i, w i ≤ C)
    (hc : ∀ y, ∃ t : Finset X, (∀ x, p x = y → x ∈ t) ∧ t.card * C ≤ D) (y : Y) :
    ∑ i ∈ S with y ∈ (U i).image p, w i ≤ D := by
  obtain ⟨t,ht,hb⟩ := hc y
  refine le_trans ?_ hb
  refine Gas.volume hn _ t U ?_ ?_
  · intro i hi
    obtain ⟨x,hx,hy⟩ := mem_image.mp (mem_filter.mp hi).2
    exact ⟨x,ht x hy,hx⟩
  intro x _
  exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
    (fun i _ _ => hn i)).trans (h x)

theorem region_parent (U : I → Finset X) (p : X → Y) (i : Atom I) :
    region (fun j => (U j).image p) i = (region U i).image p := by
  cases i
  · rfl
  exact biUnion_image.symm

def projected (U : I → Finset X) (p : X → Y) (i : Atom I) :=
  (region U i).image p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Fusion
end
