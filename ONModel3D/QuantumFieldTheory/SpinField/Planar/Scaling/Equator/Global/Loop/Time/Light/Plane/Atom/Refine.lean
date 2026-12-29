module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Wave.Region

/-! # Refinement of a plane cylinder by a larger digit record -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit word)
open Equator.Plane.Bridge (Row hit)
open scoped Classical

theorem atom_refine (ν : ProbabilityMeasure (SpinConfiguration 2)) {s t : Finset Bit}
    (hst : s ⊆ t) (x : Row s) :
    atom ν x = ∑ z : Row t, if Wave.restrictBits hst z = x then atom ν z else 0 := by
  let piece (z : Row t) : Whole ν := if Wave.restrictBits hst z = x then atom ν z else 0
  have he (z : Row t) : ⇑(piece z).val =ᵐ[ν.toMeasure] fun σ =>
      if Wave.restrictBits hst z = x then (hit z).indicator (fun _ => (1 : ℂ)) σ else 0 := by
    by_cases hz : Wave.restrictBits hst z = x
    · simpa only [piece,ite_eq_left hz] using atom_ae ν z
    · simp only [piece,ite_eq_right hz,Submodule.coe_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 ν.toMeasure] with σ hσ
      simpa only [Pi.zero_apply] using hσ
  apply Subtype.ext
  change (atom ν x).val = ↑(∑ z : Row t, piece z)
  rw [Submodule.coe_sum]
  apply Lp.ext
  have hs := (Lp.coeFn_finsetSum Finset.univ (fun z => (piece z).val)).trans
    (eventuallyEq_sum fun z _ => he z)
  filter_upwards [atom_ae ν x,hs] with σ hx hy
  rw [hx,hy,Finset.sum_apply]
  rw [Finset.sum_eq_single (readPattern t (word σ))]
  · have hr : Wave.restrictBits hst (readPattern t (word σ)) = readPattern s (word σ) := rfl
    have hz : σ ∈ hit (readPattern t (word σ)) := rfl
    by_cases hσ : σ ∈ hit x
    · have hread : readPattern s (word σ) = x := hσ
      simp [hr,hread,hσ,hz]
    · have hread : readPattern s (word σ) ≠ x := hσ
      simp [hr,hread,hσ]
  · intro z _ hz
    have hσ : σ ∉ hit z := fun h => hz h.symm
    simp [hσ]
  · simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
