module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Widths
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.FiniteSquare

/-! One fixed physical width suffices for every exterior angular
test. No bound on the total number of exterior sites is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.XY (freeState)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)

variable {D S J I : Finset Site} {E : Set Site} {Z : Reading}
    {n m v w : ℕ} {C ε : ℝ}

open Stress.Fixed (IsBoundedObservable)
open PhaseDiagram.Pressure (box_mem_iff)

private theorem enlarge (n : ℕ) :
    (box (2*n-1) : Set Site) ⊆ (box (4*n-1) : Set Site) := by
  intro x hx
  refine (box_mem_iff _ _).mpr fun i => ?_
  have := (box_mem_iff _ _).mp hx i
  omega

theorem budget (C : ℝ) (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ L : ℕ, 32 ≤ L ∧ ∀ᶠ n in atTop, ∀ (I : Finset Site) (E : Set Site) (Z : Reading),
      box (4*n-1) ⊆ I → (∀ x ∈ surface n, Clear n (n/L) x → x ∈ E) →
      IsBoundedObservable Z → (∀ σ, 0 ≤ Z σ) →
      DependsOn Z (box (2*n-1) : Set Site) → Paid n Z C →
      ∀ X : Reading, Valid X → DependsOn X (rim I : Set Site) →
      ∃ Y : Reading, Change Z X Y ε ∧ DependsOn Y E := by
  obtain ⟨δ,hδ,h₀⟩ := target count C he
  obtain ⟨m,H,L,hL,hw⟩ := widths hδ
  refine ⟨L,hL,?_⟩
  filter_upwards [hw,eventually_gt_atTop 0] with n h hn I E Z hi hE hz hpos hd hp X hx hs
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have h₅ := begin_shell hz (hd.mono (enlarge n)) hx hs
    (fun _ h => False.elim (rim_out I h.1 (hi h.2)))
  have h₆ := erase hp hδ h₁ h₂ h₃ h₄ hE
  obtain ⟨Y,hy,hy'⟩ := h₆.read hz hpos hc h₅.valid
    ((predictOld_on ..).mono (Finset.coe_subset.mpr (rim_surface hn)))
  exact ⟨Y,(h₅.trans hy).mono ((zero_add _).trans_le h₀),hy'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
