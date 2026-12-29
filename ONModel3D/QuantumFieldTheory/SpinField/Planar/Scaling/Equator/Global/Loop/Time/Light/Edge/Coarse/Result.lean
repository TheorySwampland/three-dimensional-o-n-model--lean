module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Unit

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse

open Filter Matrix MeasureTheory
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)
open scoped Topology Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit} (hν : IsFreeBoundaryState betaChi ν)

include hν

private theorem column_limit (M : Matrix (Row s) (Row s) ℂ) (b : Row s) :
    ∃ y : Plane.Whole ν, ∀ l : Filter ℕ,
      Tendsto (fun p => ‖act s M p (Plane.restrict ν p (Plane.atom ν b)) - Plane.restrict ν p y‖)
        (mesh l) (𝓝 0) := by
  choose y hy using fun a : Row s => of_approx hν
    (fun p => act s (Matrix.single a b 1) p (Wave.state.val p))
    (fun ε hε => unit_approx hν a b hε)
  refine ⟨∑ a : Row s, M a b • y a,fun l => ?_⟩
  have hε := ((Plane.atom_limit hν l b).const_mul ‖M‖)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Row s)) fun a _ =>
    (hy a l).const_mul ‖M a b‖
  simp only [mul_zero,Finset.sum_const_zero] at hε hsum
  have ht := hε.add hsum
  rw [zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_total hν l s] with p hp
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (act s M p (Plane.sampleAtom p b)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact ((act s M p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (act_bound M p) (norm_nonneg _))
  · rw [act_of_subset M hp,column hp,map_sum,← Finset.sum_sub_distrib]
    simp only [map_smul,← smul_sub,← norm_smul,act_of_subset _ hp]
    exact norm_sum_le _ _

private theorem atom_limit (M : Matrix (Row s) (Row s) ℂ) (b : Row t) :
    ∃ y : Plane.Whole ν, ∀ l : Filter ℕ,
      Tendsto (fun p => ‖act s M p (Plane.restrict ν p (Plane.atom ν b)) - Plane.restrict ν p y‖)
        (mesh l) (𝓝 0) := by
  let u := s ∪ t
  let hs : s ⊆ u := Finset.subset_union_left
  let ht : t ⊆ u := Finset.subset_union_right
  let N : Matrix (Row u) (Row u) ℂ :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row u)).symm (Wave.onRegion hs M)
  choose y hy using fun c : Row u => column_limit hν N c
  let z (c : Row u) := if Wave.restrictBits ht c = b then y c else 0
  let x (c : Row u) := if Wave.restrictBits ht c = b then Plane.atom ν c else 0
  have hx : Plane.atom ν b = ∑ c : Row u, x c := Plane.atom_refine ν ht b
  refine ⟨∑ c : Row u, z c,fun l => ?_⟩
  have hlim (c : Row u) : Tendsto (fun p => ‖act u N p (Plane.restrict ν p (x c)) -
      Plane.restrict ν p (z c)‖) (mesh l) (𝓝 0) := by
    by_cases hc : Wave.restrictBits ht c = b
    · simpa only [x,z,ite_eq_left hc] using hy c l
    simp only [x,z,ite_eq_right hc,map_zero,sub_zero,norm_zero]
    exact tendsto_const_nhds
  have hs' := tendsto_finsetSum (Finset.univ : Finset (Row u)) fun c _ => hlim c
  rw [Finset.sum_const_zero] at hs'
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hs'
  filter_upwards [eventually_total hν l u] with p hp
  have he : act u N p = act s M p := by
    rw [act_of_subset N hp,act_of_subset M (hs.trans hp)]
    exact onRegion_trans hs hp M
  rw [← he,hx,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

/-- Every fixed finite digit operator acts on the whole plane and intertwines
the finite wave actions in the strong limit. -/
theorem representation (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    ∃ T : Plane.Whole ν →L[ℂ] Plane.Whole ν, ‖T‖ ≤ ‖M‖ ∧
      ∀ (l : Filter ℕ) (x : Plane.Whole ν),
        Tendsto (fun p => ‖act s M p (Plane.restrict ν p x) - Plane.restrict ν p (T x)‖)
          (mesh l) (𝓝 0) := by
  apply linear_of_total hν (act s M) (norm_nonneg _) (act_bound M) _ (Plane.atom_dense ν)
  rintro _ ⟨t,b,rfl⟩
  exact atom_limit hν M b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge.Coarse
end
