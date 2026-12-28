module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Pair

/-! # Collective pinning of a finite set of coarse sites -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s : ℕ}
    {i j : Site} {I J : Finset Site}

theorem outer_pairwise (hs : 1 ≤ s) :
    Pairwise fun i j => Disjoint (outer s (center s i)) (outer s (center s j)) := by
  intro i j hij
  apply outer_disjoint
  rw [dist_center]
  have hp : (1 : ℝ) ≤ s := by exact_mod_cast hs
  nlinarith [dist_one_of_ne hij]

theorem block_pairwise (hs : 1 ≤ s) : Pairwise fun i j => Disjoint (block s i) (block s j) :=
  fun _ _ hij => Field.pair_disjoint (by exact le_rfl) (by exact le_rfl) (outer_pairwise hs hij)

theorem block_disjoint (hs : 1 ≤ s) (hd : Disjoint I J) :
    Disjoint (I.biUnion (block s)) (J.biUnion (block s)) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp hy
  have hn : i ≠ j := fun he => Finset.disjoint_left.mp hd hi (he.symm ▸ hj)
  exact Finset.disjoint_left.mp (block_pairwise hs hn) hxi hxj

namespace Field

def group (s : ℕ) (I Ω : Finset Site) : ℝ :=
  p Ω (I.biUnion (block s)) / ∏ i ∈ I, p Ω (block s i)

theorem group_pos (s : ℕ) (I Ω : Finset Site) : 0 < group s I Ω :=
  div_pos (p_pos _ _) (Finset.prod_pos fun _ _ => p_pos _ _)

theorem tendsto_collective (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s)
    (I : Finset Site) :
    Tendsto (fun m => p (box m) (I.biUnion (block s))) atTop
      (𝓝 (∫ σ, ∏ i ∈ I, raw s (center s i) (block s i) 1 σ ∂ν.toMeasure)) := by
  have hu : unionOf (fun i : ↥I => block s i.val) = I.biUnion (block s) := by
    ext x
    simp
  have he (σ : SpinConfiguration 2) :
      (∏ i ∈ I, raw s (center s i) (block s i) 1 σ) =
        ∏ i : ↥I, raw s (center s i.val) (block s i.val) 1 σ :=
    Finset.prod_subtype I (fun _ => .rfl) _
  simp only [he, ← hu]
  exact tendsto_raw_prod (K := ↥I) (u := fun _ => s) (v := fun i => center s i.val)
    (A := fun i => block s i.val) hν (fun _ => hs) (fun _ => by exact le_rfl)
    (fun _ _ h => outer_pairwise hs (Subtype.val_injective.ne h)) (fun _ => 1)
    (fun _ => 1) (fun _ _ _ _ => rfl)

theorem tendsto_group (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) (I : Finset Site) :
    Tendsto (fun m => group s I (box m)) atTop
      (𝓝 (∫ σ, ∏ i ∈ I, H ν s i σ ∂ν.toMeasure)) := by
  simp only [H, pin, Finset.prod_div_distrib, integral_div]
  exact (tendsto_collective hν hs I).div (tendsto_finsetProd I fun i _ =>
    tendsto_p hν hs (show block s i ⊆ move (center s i) (box s) from le_rfl) 1)
    (Finset.prod_pos fun _ _ => integral_raw_pos _ _ _ _ _).ne'

end Field

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
