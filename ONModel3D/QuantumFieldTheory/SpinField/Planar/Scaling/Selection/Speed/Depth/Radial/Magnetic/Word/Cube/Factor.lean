module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Clearance

/-! The comparison with a single separated set of arbitrary size
can be applied at each individual radius. The cost depends only
on the number of deletions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube

open MeasureTheory NonGaussian Finset
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics (shift)
open scoped Topology Classical

variable {I : Type} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s : I → ℕ} {x : I → Site} {F G : I → Observable} {H : Observable}
    {A C : ℝ} {i j : I}

def cut (ν : ProbabilityMeasure (SpinConfiguration 2)) (s : I → ℕ) (x : I → Site) (i : I) :=
  factor ν (localCut (s i) (x i))

theorem Clear.near (h : Clear s x) (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : I) :
    Near (s i) (x i) (cut ν s x i) :=
  ⟨continuous_factor _ _,localRim (s i) (x i),
    factor_depends ν (localCut_ends (h.pos i) _),fun _ h => localRim_le h⟩

theorem deletion (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {I : Type} {s : I → ℕ} {x : I → Site}, Clear s x →
      ∀ t : Finset I, (∫ σ, ∏ i ∈ t, cut ν s x i σ ∂ν.toMeasure) ≤ C^t.card := by
  obtain ⟨M,_,hM⟩ := uniform_separated ht 5 (by norm_num)
  refine ⟨Real.exp (2*M),Real.exp_pos _,?_⟩
  intro I s x h t
  refine integral_prod_factor_le hν (fun i => localCut_ends (h.pos i) (x i))
    h.disjoint ?_ t
  intro i T hi
  refine hM (s i) (Nat.cast_pos.mpr (h.pos i)) (x i) _ _ (fun _ hu => localRim_le hu) ?_
  intro u hu v hv
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  exact h.apart (fun he : i = j => hi (he.symm ▸ hj)) hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube
end
