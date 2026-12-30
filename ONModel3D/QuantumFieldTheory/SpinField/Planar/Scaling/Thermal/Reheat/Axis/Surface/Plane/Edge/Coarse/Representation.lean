module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse.Strong

/-! Each bounded matrix on a fixed digit set has an operator on
the entire infinite-volume row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Edge.Coarse (act act_of_subset volume_limit act_bound cell coefficient join)

open Matrix
open Light.Edge (onRegion_trans)
open scoped Matrix.Norms.L2Operator

variable (β : Band)
local notation "rowLaw" => (XY.freeState β)

variable {s t : Finset Bit}

private theorem column_limit (M : Matrix (Row s) (Row s) ℂ) (b : Row s) :
    ∃ y : Whole β, ∀ l : Filter ℕ,
      Tendsto (fun p => ‖act s M p (restrict β p (Light.Plane.atom rowLaw b)) - restrict β p y‖)
        (mesh l) (𝓝 0) := by
  choose y hy using fun a : Row s => of_approx β
    (fun p => act s (Matrix.single a b 1) p (sampleVector β p))
    (fun ε hε => unit_approx β a b hε)
  refine ⟨∑ a : Row s, M a b • y a,fun l => ?_⟩
  have hε := ((Surface.Plane.atom_limit β l b).const_mul ‖M‖)
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Row s)) fun a _ =>
    (hy a l).const_mul ‖M a b‖
  simp only [mul_zero,Finset.sum_const_zero] at hε hsum
  have ht := hε.add hsum
  rw [zero_add] at ht
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [eventually_total β l s] with p hp
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (act s M p (sampleAtom β p b)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact ((act s M p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (act_bound M p) (norm_nonneg _))
  · rw [act_of_subset M hp,column β hp,map_sum,← Finset.sum_sub_distrib]
    simp only [map_smul,← smul_sub,← norm_smul,act_of_subset _ hp]
    exact norm_sum_le _ _

private theorem atom_limit (M : Matrix (Row s) (Row s) ℂ) (b : Row t) :
    ∃ y : Whole β, ∀ l : Filter ℕ,
      Tendsto (fun p => ‖act s M p (restrict β p (Light.Plane.atom rowLaw b)) - restrict β p y‖)
        (mesh l) (𝓝 0) := by
  let u := s ∪ t
  let hs : s ⊆ u := Finset.subset_union_left
  let ht : t ⊆ u := Finset.subset_union_right
  let N : Matrix (Row u) (Row u) ℂ :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Row u)).symm (Wave.onRegion hs M)
  choose y hy using fun c : Row u => column_limit β N c
  let z (c : Row u) := if Wave.restrictBits ht c = b then y c else 0
  let x (c : Row u) := if Wave.restrictBits ht c = b then Light.Plane.atom rowLaw c else 0
  have hx : Light.Plane.atom rowLaw b = ∑ c : Row u, x c := Light.Plane.atom_refine rowLaw ht b
  refine ⟨∑ c : Row u, z c,fun l => ?_⟩
  have hlim (c : Row u) : Tendsto (fun p => ‖act u N p (restrict β p (x c)) -
      restrict β p (z c)‖) (mesh l) (𝓝 0) := by
    by_cases hc : Wave.restrictBits ht c = b
    · simpa only [x,z,ite_eq_left hc] using hy c l
    simp only [x,z,ite_eq_right hc,map_zero,sub_zero,norm_zero]
    exact tendsto_const_nhds
  have hs' := tendsto_finsetSum (Finset.univ : Finset (Row u)) fun c _ => hlim c
  rw [Finset.sum_const_zero] at hs'
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hs'
  filter_upwards [eventually_total β l u] with p hp
  have he : act u N p = act s M p := by
    rw [act_of_subset N hp,act_of_subset M (hs.trans hp)]
    exact onRegion_trans hs hp M
  rw [← he,hx,map_sum,map_sum,map_sum,← Finset.sum_sub_distrib]
  exact norm_sum_le _ _

/-- Every fixed finite digit operator acts on the whole plane and intertwines
the finite wave actions in the strong limit. -/
theorem representation (s : Finset Bit) (M : Matrix (Row s) (Row s) ℂ) :
    ∃ T : Whole β →L[ℂ] Whole β, ‖T‖ ≤ ‖M‖ ∧
      ∀ (l : Filter ℕ) (x : Whole β),
        Tendsto (fun p => ‖act s M p (restrict β p x) - restrict β p (T x)‖)
          (mesh l) (𝓝 0) := by
  apply linear_of_total β (act s M) (norm_nonneg _) (act_bound M) _ (Light.Plane.atom_dense rowLaw)
  rintro _ ⟨t,b,rfl⟩
  exact atom_limit β M b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Coarse
end
