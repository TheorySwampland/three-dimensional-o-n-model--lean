module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cell.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-! When both colours observe the same spin, the precision after
merging the two white coordinates is the sum of their precisions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open Critical StatisticalMechanics NonGaussian

namespace Pulse.Cell


open Height.Distance
open scoped Classical

variable {I : Type} {N : Nets} {ν : Grid.Law} {r : ℕ} {ω : Nets.Sample}
    {b : Bool} {j : I → Nets.Label} {A : Finset I} {X : ℝ} {x : Profile}

theorem site_mem (k : Row N r ω j A) :
    site N r ω j A k ∈ (Block.whitePanel N ν r ω b j A X x).support := by
  obtain ⟨hz,he⟩ := mem_sites.mp k.2.property
  exact Block.mem_white.mpr ⟨hz, k.1.val,Block.mem_owners.mpr ⟨k.1.property,he⟩⟩

theorem precision_pos (hν : IsFreeBoundaryState betaChi ν)
    (hx : ∀ i ∈ A, 0 < N.varying ω b x (j i)) {i : I} (hi : i ∈ A) :
    0 < Block.precision N ν ω b x (j i) :=
  div_pos (hx i hi) (Threshold.boxSum_pos hν _)

theorem row_sum (hν : IsFreeBoundaryState betaChi ν)
    (hx : ∀ i ∈ A, 0 < N.varying ω b x (j i)) {z : Site} (hz : z ∈ box r) :
    (∑ k ∈ Finset.univ.filter (fun k => site N r ω j A k = z),
      amp N ν r ω b j A x k ^ 2) =
      ∑ i ∈ Block.owners N ω j A z, Block.precision N ν ω b x (j i) := by
  rw [Finset.sum_filter,Fintype.sum_sigma,Block.owners,Finset.sum_filter,
    ← Finset.sum_coe_sort A]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases he : Block.nearestSite N ω (j i.val).1 z = (j i.val).2
  · have ha : z ∈ sites N r ω (j i.val) := mem_sites.mpr ⟨hz,he⟩
    rw [ite_eq_left he,Fintype.sum_eq_single (⟨z,ha⟩ : ↥(sites N r ω (j i.val)))]
    · rw [ite_eq_left (by rfl),amp, Real.sq_sqrt (precision_pos hν hx i.property).le]
    · intro y hy
      exact ite_eq_right fun h => hy (Subtype.ext h)
  · rw [ite_eq_right he]
    refine Finset.sum_eq_zero fun y _ => ite_eq_right ?_
    intro hy
    change y.val = z at hy
    have hm := (mem_sites.mp y.property).2
    exact he (hy ▸ hm)

theorem info_merge (hν : IsFreeBoundaryState betaChi ν) (hX : 0 < X)
    (hx : ∀ i ∈ A, 0 < N.varying ω b x (j i)) (r : ℕ) (μ : Grid.Law)
    (S U V : Finset Site) :
    let Y := Block.whitePanel N ν r ω b j A X x
    trueInfo μ S U V (white N ν r ω b j A x) ≤
      trueInfo μ S U V (pointReading (fun u : ↥Y.support => u.val)
        (fun u => Real.sqrt (Y.weight u.val / X))) := by
  intro Y
  have he (y : Site) : Y.weight y / X =
      ∑ i ∈ Block.owners N ω j A y, Block.precision N ν ω b x (j i) := by
    exact mul_div_cancel_left₀ _ hX.ne'
  have hp (y : ↥Y.support) : 0 < Y.weight y.val / X := by
    rw [he]
    exact Finset.sum_pos
      (fun _ hi => precision_pos hν hx (Block.mem_owners.mp hi).1)
      (Block.mem_white.mp y.property).2
  refine Pulse.info_merge (site N r ω j A) (amp N ν r ω b j A x)
    Y.support (fun y => Real.sqrt (Y.weight y.val / X)) (fun k => site_mem k)
    (fun y => Real.sqrt_pos.mpr (hp y)) ?_ μ S U V
  intro y
  rw [Real.sq_sqrt (hp y).le,he,row_sum hν hx (Block.mem_white.mp y.property).1]

end Pulse.Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
