module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Cascade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Profiles
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Chart.Corner

/-! Endpoint cubes may be removed even after earlier angular sites
on the incident faces have disappeared. Only a cover by the six
coordinate planes is required for the conditioning sites. -/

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

open Stiffness.Geometry (mem_move_box)

def Paid (n : ℕ) (Z : Reading) (C : ℝ) : Prop :=
  ∀ I : Finset Site, Far n I → DependsOn Z (I : Set Site)ᶜ ∧ PatchBound Z (rim I) C

def TipCost (m v : ℕ) (ε : ℝ) : Prop :=
  ∀ (o : Site) (J P Q : Finset Site), Equator.Prior.Sheet.Covered 6 1 J →
    P ⊆ move o (box (2*v)) → Disjoint Q (move o (box (m*(2*v)))) →
    Layer.cmi (freeState betaChi) J P Q ≤ ε^2/4

theorem tip_cost (he : 0 < ε) : ∃ m : ℕ, ∀ᶠ v in atTop, TipCost m v ε := by
  obtain ⟨m,h⟩ := Chart.covered_corner free_at_chi 6 1 (ε^2/4) (by positivity)
  have ht : Tendsto (fun v : ℕ => 2*v) atTop atTop :=
    tendsto_id.const_mul_atTop' (show 0 < (2:ℕ) by omega)
  exact ⟨m,ht.eventually h⟩

theorem faces (hd : D ⊆ surface n) : Equator.Prior.Sheet.Covered 6 1 D := by
  refine Chart.faces (r := 4*(n:ℤ)) fun x hx => ?_
  obtain ⟨i,hi⟩ := (on_surface (hd hx)).2
  refine ⟨i,?_⟩
  by_cases h : 0 ≤ x i
  · exact .inl ((abs_of_nonneg h).symm.trans hi)
  rw [abs_of_neg (lt_of_not_ge h)] at hi
  exact .inr (by omega)

private theorem larger {a b : ℕ} (o : Site) (h : a ≤ b) :
    move o (box a) ⊆ move o (box b) := by
  intro x hx
  exact mem_move_box.mpr fun i => (mem_move_box.mp hx i).trans (Int.ofNat_le.mpr h)

theorem tip_step (hp : Paid n Z C) (hv : (m+1)*(2*v)+1 ≤ n)
    (he : TipCost m v ε) (hd : D ⊆ surface n) (c : Tip) :
    ∃ S : Finset Site, Erasable Z C ε D S ∧ D \ S ⊆ surface n ∧
      ∀ x ∈ D \ S, ¬ End n v c x := by
  let o := center n c
  let S := D ∩ move o (box (2*v))
  let I := move o (box ((m+1)*(2*v)))
  have h₁ : S ⊆ I := Finset.inter_subset_right.trans
    (larger o (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₂ := hp I (far_cube hv 0 (center_far n c 0))
  have h₃ : record D I S ⊆ surface n :=
    (Finset.sdiff_subset.trans Finset.inter_subset_left).trans hd
  refine ⟨S,⟨I,h₁,h₂.1,h₂.2,he o _ _ _ (faces h₃) Finset.inter_subset_right ?_⟩,
    Finset.sdiff_subset.trans hd,fun x hx h => (Finset.mem_sdiff.mp hx).2 ?_⟩
  · refine Finset.disjoint_left.mpr fun x hx h => ?_
    exact rim_out I hx (larger o (Nat.mul_le_mul_right _ m.le_succ) h)
  exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx).1,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Shell
end
