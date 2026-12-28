module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Geometry

/-! A normalized cut is a local test with uniformly bounded first
prediction. The prediction radius can be any integer strictly larger
than the cut radius. No uniform supremum bound is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open StatisticalMechanics.PhaseDiagram NonGaussian
open NonGaussian.Threshold (free_at_chi)
open Critical.Cut (crossing crossing_ends box_subset)
open Stress.Fixed.Construction.WallGate

variable {r k : ℕ}

theorem cut_sites (hr : r < k) (e : LatticeBond) (he : e ∈ crossing (box r)) :
    e.1 ∈ box k ∧ target e ∈ box k := by
  obtain ⟨hx,hy⟩ := crossing_ends he
  exact ⟨box_subset hr hx,box_subset hr hy⟩

theorem cut_depends (hr : r < k) : DependsOn (density r) (box k : Set Site) :=
  Door.factor_depends _ (cut_sites hr)

private theorem prediction_product (hr : r < k) :
    prediction (density r) k = ∫ σ, density r σ * density (4 * k) σ ∂vacuum := by
  have hd : DependsOn (density r) (box (4 * k / 2) : Set Site) :=
    cut_depends (by omega)
  rw [Source.prediction_eq (by omega : 0 < k) (Source.density_nonneg r)]
  change (∫ σ, density r σ ∂Source.free (4 * k)) = _
  rw [← Source.density_free hd]
  simp_rw [mul_comm (density r _)]

private theorem separation (x : Site) (hx : x ∈ box k) (y : Site) (hy : y ∈ Door.rim k) :
    (k : ℝ) ≤ ‖x - y‖ := by
  rw [norm_sub_rev]
  linarith only [Critical.mem_box_norm.mp hx,(Door.mem_rim.mp hy).1,norm_sub_norm_le y x,
    Nat.cast_nonneg (α := ℝ) k]

theorem prediction_bound (ht : Current.BoundedTwist) :
    ∃ D > (0 : ℝ), ∀ {r k : ℕ}, r < k → prediction (density r) k ≤ D := by
  obtain ⟨C,_,h⟩ := Door.uniform_separated ht 1 zero_le_one
  refine ⟨Real.exp (2 * C),Real.exp_pos _,?_⟩
  intro r k hr
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < k := by positivity
  have hd : Disjoint (box k) (Door.rim k) := by
    refine Finset.disjoint_left.mpr fun x hx hy => hp.not_ge ?_
    simpa using separation x hx x hy
  have he : Disjoint (crossing (box r)) (Door.cuts k) :=
    Finset.disjoint_left.mpr fun e hu hv =>
      Finset.disjoint_left.mp hd (cut_sites hr e hu).1 (Door.cuts_rim hk e hv).1
  have hu := h k hp 0 (box k) (Door.rim k)
    (fun x hx => by rw [sub_zero, one_mul]; exact Critical.mem_box_norm.mp hx) separation
  have hm := Door.mass_upper free_at_chi (cut_sites hr) (Door.cuts_rim hk) hd hu
  rw [prediction_product hr]
  let ν := XY.freeState betaChi
  change (∫ σ, Door.factor ν (crossing (box r)) σ * Door.factor ν (Door.cuts k) σ
    ∂ν.toMeasure) ≤ _
  simp only [Door.factor,div_mul_div_comm,← Door.tilt_union he,integral_div]
  exact (div_le_iff₀ (mul_pos (Door.mass_pos ..) (Door.mass_pos ..))).mpr
    (hm.trans_eq (mul_assoc _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
