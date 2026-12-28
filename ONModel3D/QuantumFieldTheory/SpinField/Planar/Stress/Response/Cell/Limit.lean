module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Cell.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Replacement

/-! The averaged probes retain both separated limits. In the reference
term only a uniform bound for a separated word is required. In the error term
the uniform bound follows from the same three-box test as for fixed probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open ContactGrid QFTInfra.CFT
open Critical.Interaction hiding radius
open NonGaussian


variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {D : Calibration}
    {p : Part} {Y : ℕ → Observable} {u : Test}

namespace Buffer

variable (d : Buffer u)

def family (n : ℕ) : Test := d.sample (mesh n).val

theorem eventual_scale :
    ∀ᶠ n in atTop, d.scale (mesh n).val = (mesh n).val := by
  filter_upwards [mesh_vanishing.eventually (gt_mem_nhds d.pos)] with n hn
  exact d.scale_eq (mesh n).property.le hn.le

theorem tendsto_test_delta (p : Part) (l : Colors) (t : Index)
    {X : ℕ → Sites → ℝ} (hX : IsBoundedUnder (· ≤ ·) (meshFilter mesh (d.triple p))
      (norm ∘ fun q : ℕ × Sites => X q.1 q.2)) :
    Tendsto (fun n => gridSum (mesh n) (test (d.family n) p l t) (X n) -
      gridSum (mesh n) (test u p l t) (X n)) atTop (𝓝 0) := by
  have he := tendsto_grid_delta (X := X) (F := fun r => test (d.sample r) p l t)
    mesh_vanishing (d.triple_compact p) (d.continuous_test p l t)
    (fun r => d.test_support r p l t) hX
  rw [d.sample_zero] at he
  exact he

theorem tendsto_measured (hs : Small p Y) (hν : IsFreeBoundaryState betaChi ν)
    (h : ThreeBox ν z) :
    Tendsto (fun n => measured ν z n (d.family n) p (scaled Y n)) atTop (𝓝 0) := by
  have ht (l : Colors) (t : Index) :
      Tendsto (fun n => gridSum (mesh n) (test (d.family n) p l t)
        (wordAt ν z (mesh n) l (orbitSum (Insertion.pair t) p (scaled Y n))))
        atTop (𝓝 0) := by
    have hK := hs.tendsto_orbit hν h (d.triple_compact p) (d.triple_injective p) l
      (Insertion.pair t)
    have hd := d.tendsto_test_delta p l t (X := fun n =>
      wordAt ν z (mesh n) l (orbitSum (Insertion.pair t) p (scaled Y n)))
      hK.norm.isBoundedUnder_le
    simpa only [zero_add, sub_add_cancel] using hd.add (hs.tendsto_test hν h u l t)
  have he := tendsto_finsetSum (Finset.univ : Finset Colors) fun l _ =>
    tendsto_finsetSum (Finset.univ : Finset Index) fun t _ => ht l t
  simpa only [measured, Finset.sum_const_zero] using he

theorem tendsto_reference (hS : IsRawField S) (ht : IsConformalStressTensor μ K Δ B G T)
    (hsep : Separated ν Δ B z D (correlations G) mesh) (p : Part) :
    Tendsto (fun n => reference ν S Δ B z D n (d.family n) p) atTop (𝓝 (reading T u p)) := by
  let W : Part → Width := fun _ => .reference
  let X (l : Colors) (t : Index) (n : ℕ) :=
    word ν Δ B z D (mesh n) n (slots W l t)
  have hd (l : Colors) (t : Index) := d.tendsto_test_delta p l t (X := X l t)
    (bounded_meshDifferences (K := correlations G) (fun _ _ => ht.conformal.smooth _ _) hsep
      (slots_allowed (W := W) (fun _ => trivial) l t) [] (d.triple_compact p)
        (d.triple_injective p))
  have he := tendsto_finsetSum (Finset.univ : Finset Colors) fun l _ =>
    tendsto_finsetSum (Finset.univ : Finset Index) fun t _ => hd l t
  simp only [Finset.sum_const_zero, Finset.sum_sub_distrib] at he
  have hr (n : ℕ) (v : Test) : reference ν S Δ B z D n v p =
      ∑ l, ∑ t, gridSum (mesh n) (test v p l t) (X l t n) :=
    smeared_eq_lattice ν Δ B z D hS _ _ W v.compact_magnetic (v.isWindow p)
  have hf := Response.tendsto_reference hS ht hsep u p
  simp only [hr] at hf ⊢
  simpa only [zero_add, sub_add_cancel] using he.add hf

end Buffer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Cell
end
