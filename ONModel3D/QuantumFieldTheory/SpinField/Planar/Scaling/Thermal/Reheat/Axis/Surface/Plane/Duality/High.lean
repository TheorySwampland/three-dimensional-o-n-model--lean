module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Dagger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.High
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.High
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Dagger
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Column

/-! High digits are removed with a summable error, estimated
between fixed cylinder vectors using their finite wave samples. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Equator.Plane (block layer mem_block)
open scoped Matrix.Norms.L2Operator

variable (β : Band)

open Matrix
open Lower.Duality (reduce_uniform)
open Light.Plane (atom)
open Light.Edge (budget toll toll_sum toll_nonneg move_column)
open Surface.Plane.Edge (digit digit_strong digit_matrix_limit smooth_cylinder norm_sampleAtom_le)

private theorem cylinder_entry_limit
    {s a b : Finset Bit} (M : Matrix (Row s) (Row s) ℂ) (x : Row a) (y : Row b) :
    Tendsto (fun p => inner ℂ (sampleAtom β p x) (Light.Edge.Coarse.act s M p (sampleAtom β p y))) (mesh atTop)
      (𝓝 (inner ℂ (atom (XY.freeState β) x) (digit β s M (atom (XY.freeState β) y)))) := by
  refine move_column (E := Wave.Layer) (Light.Edge.Coarse.act s M)
    (fun p => restrict β p (atom (XY.freeState β) x)) (fun p => restrict β p (atom (XY.freeState β) y))
    (fun p => sampleAtom β p x) (fun p => sampleAtom β p y) (Light.Edge.Coarse.act_bound M)
    (fun p => Edge.Coarse.restrict_le p (atom (XY.freeState β) y)) ?_ (atom_limit β atTop x) (atom_limit β atTop y) ?_
  · exact (Edge.Coarse.eventually_total β atTop a).mono fun p hp => norm_sampleAtom_le β p hp x
  · exact digit_matrix_limit β s M (digit β s M) (digit_strong β s M atTop) (atom (XY.freeState β) x) (atom (XY.freeState β) y)

theorem high {B : Finset Sweep.Site} {d : ℕ} {s : Finset Bit}
    (hs : Disjoint s (block d B)) (M : Matrix (Row s) (Row s) ℂ) :
    ∃ (u : Finset Bit) (N : Matrix (Row u) (Row u) ℂ), (∀ i ∈ u, i.1 ∉ B) ∧ ‖N‖ ≤ ‖M‖ ∧
      ∀ {a b : Finset Bit} (x : Row a) (y : Row b), (∀ i ∈ a, i.2 < d) → (∀ i ∈ b, i.2 < d) →
        ‖inner ℂ (atom (XY.freeState β) x) (digit β s M (atom (XY.freeState β) y)) -
          inner ℂ (atom (XY.freeState β) x) (digit β u N (atom (XY.freeState β) y))‖ ≤ 4*‖M‖*budget B d := by
  classical
  let u := s.filter (fun i => i.1 ∉ B)
  have hu : u ⊆ s := Finset.filter_subset _ _
  obtain ⟨N, hN, hr⟩ := reduce_uniform hu M
  refine ⟨u, N, fun i hi => (Finset.mem_filter.mp hi).2, hN, ?_⟩
  intro a b x y ha hb
  apply le_of_tendsto ((cylinder_entry_limit β M x y).sub (cylinder_entry_limit β N x y)).norm
  filter_upwards [Edge.Coarse.eventually_total β atTop s, Edge.Coarse.eventually_total β atTop a,
    Edge.Coarse.eventually_total β atTop b] with p hp hpa hpb
  have hbits (i : Bit) (hi : i ∈ s \ u) : i.1 ∈ B ∧ d ≤ i.2 := by
    obtain ⟨his, hiu⟩ := Finset.mem_sdiff.mp hi
    have hiB : i.1 ∈ B := by
      by_contra h
      exact hiu (Finset.mem_filter.mpr ⟨his, h⟩)
    exact ⟨hiB, le_of_not_gt fun hd => Finset.disjoint_left.mp hs his (mem_block.mpr ⟨hiB, hd⟩)⟩
  have hsub : s \ u ⊆ block p.2.2 B \ block d B := by
    intro i hi
    obtain ⟨his, _⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨mem_block.mpr ⟨(hbits i hi).1, (mem_block.mp (hp his)).2⟩,
      Finset.disjoint_left.mp hs his⟩
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg (f := toll) hsub (fun i _ _ => toll_nonneg i)).trans
    (toll_sum B p.2.2 d)
  have hx := smooth_cylinder β (B := B) hpa x ha
  have hy := smooth_cylinder β (B := B) hpb y hb
  rw [Light.Edge.Coarse.act_of_subset M hp, Light.Edge.Coarse.act_of_subset N (hu.trans hp)]
  refine (hr hp (sampleAtom β p x) (sampleAtom β p y) hx.1 hy.1 ?_ ?_).trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))
  · intro i hi
    simpa only [mul_one] using hx.2 i _ (hbits i hi).1 (hbits i hi).2
  · intro i hi
    simpa only [mul_one] using hy.2 i _ (hbits i hi).1 (hbits i hi).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality
end
