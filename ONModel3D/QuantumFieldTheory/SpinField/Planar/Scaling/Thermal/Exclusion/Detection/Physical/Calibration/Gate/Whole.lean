module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Refine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense

/-! An equality of pointwise products determines the whole-plane
action of any lattice reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate

open Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Plane (Bit word)
open Equator.Plane.Bridge (Row Config hit)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole restrict atom sampleAtom atom_ae)
open Equator.Loop.Time.Light.Edge
open Planar.Recovery.Plane.Hole (Reading)

open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {s : Finset Bit} {i : ℕ} {u : ℕ → Reading}

open UniqueCFT.Entropy (readPattern)
open Equator.Plane.Bridge (measurable_hit)

private theorem atom_test {v w : Whole ν}
    (h : ∀ t : Finset Bit, s ⊆ t → ∀ x : Row t, ⟪atom ν x,v⟫_ℂ = ⟪atom ν x,w⟫_ℂ) :
    v = w := by
  have ht (t : Finset Bit) (x : Row t) : ⟪atom ν x,v⟫_ℂ = ⟪atom ν x,w⟫_ℂ := by
    rw [Plane.atom_refine ν (show t ⊆ t ∪ s from Finset.subset_union_left) x,sum_inner,sum_inner]
    refine Finset.sum_congr rfl fun z _ => ?_
    split
    · exact h _ Finset.subset_union_right z
    simp only [inner_zero_left]
  let L := innerSL ℂ (v-w)
  have hL : (⊤ : Submodule ℂ (Whole ν)) ≤ L.ker := by
    rw [← Plane.atom_dense ν]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro _ ⟨t,z,rfl⟩
    change ⟪v-w,atom ν z⟫_ℂ = 0
    rw [← inner_conj_symm (𝕜 := ℂ) (v-w) (atom ν z),inner_sub_right,ht,sub_self,map_zero]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp (hL (Submodule.mem_top (x := v-w))))

include hν hW in
theorem row_read {v w : Whole ν}
    (hw : ⇑w.val =ᵐ[ν.toMeasure] fun σ => ((u i).value σ : ℂ) * v.val σ) :
    rowWeak ν W i (Reading.multiplier u) v = w := by
  refine atom_test (s := (u i).s) fun t ht x => ?_
  rw [read_inner hν hW (u := u) (i := i) x ht]
  change _ * ⟪(atom ν x).val,v.val⟫_ℂ = ⟪(atom ν x).val,w.val⟫_ℂ
  rw [atom,L2.inner_indicatorConstLp_one,L2.inner_indicatorConstLp_one,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurable_hit x),ae_restrict_of_ae hw] with σ hσ hv
  have hz : readPattern t (word σ) = x := hσ
  rw [hv,← hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Gate
end
