module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Tube.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube.Lattice

/-! Delete one box at a time. The costs of a covering family add in the
exponent, at every coupling below the critical one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Tube
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory NonGaussian Filter
open scoped Topology

open Angle
open XY.Current (internalBonds)

variable {β : ℝ}

variable {Ω S U : Finset Site} {D E : Finset LatticeBond} {C : ℝ}

/-- A family of local comparisons adds its costs in the exponent.
All response bounds refer to the unmodified ambient graph. -/
theorem marginal_upper_cover [Coupling β] {ι : Type} (o : ↥Ω) (h : E ⊆ D) (hD : D ⊆ internalBonds Ω)
    (Z : Finset ι) (B : ι → Finset Site)
    (hcover : ∀ e ∈ D \ E, ∃ z ∈ Z, e.1 ∈ B z ∧ target e ∈ B z)
    (hd : ∀ z ∈ Z, Disjoint (B z) S)
    (hC : ∀ z ∈ Z, UniformCross Ω (B z) S C) (a : ↥Ω → Circle) :
    marginal (region Ω S) (Tube.weight β o D) a ≤
      Real.exp (Z.card * (2 * C ^ 2)) * marginal (region Ω S) (Tube.weight β o E) a := by
  classical
  induction Z using Finset.induction_on generalizing D with
  | empty =>
    have he : D ⊆ E := by
      intro e he
      by_contra hn
      obtain ⟨z, hz, _⟩ := hcover e (Finset.mem_sdiff.mpr ⟨he, hn⟩)
      exact Finset.notMem_empty z hz
    simp [Finset.Subset.antisymm he h]
  | @insert z Z hz ih =>
    let F := E ∪ D.filter fun e => ¬ (e.1 ∈ B z ∧ target e ∈ B z)
    have hEF : E ⊆ F := Finset.subset_union_left
    have hFD : F ⊆ D := Finset.union_subset h (Finset.filter_subset _ _)
    have hcut (e : LatticeBond) (he : e ∈ D \ F) : e.1 ∈ B z ∧ target e ∈ B z := by
      obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
      by_contra hn'
      exact hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, hn'⟩))

    have hr (e : LatticeBond) (he : e ∈ F \ E) :
        ∃ b ∈ Z, e.1 ∈ B b ∧ target e ∈ B b := by
      obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
      obtain ⟨b, hb, hboth⟩ := hcover e (Finset.mem_sdiff.mpr ⟨hFD he, hn⟩)
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ((Finset.mem_filter.mp ((Finset.mem_union.mp he).resolve_left hn)).2 hboth).elim
      · exact ⟨b, hb, hboth⟩
    have h₁ := marginal_upper_lattice (β := β) o hFD hD hcut (hd z (Finset.mem_insert_self _ _))
      (hC z (Finset.mem_insert_self _ _)) a
    have h₂ := ih hEF (hFD.trans hD) hr
      (fun b hb => hd b (Finset.mem_insert_of_mem hb))
      (fun b hb => hC b (Finset.mem_insert_of_mem hb))
    rw [Finset.card_insert_of_notMem hz, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
      add_comm, Real.exp_add, mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Tube
end
