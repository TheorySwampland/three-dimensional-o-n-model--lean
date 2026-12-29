module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Sample

/-! Apply the same finite comparison to the two real probes,
keeping all constants independent of the exterior mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}



open Infrared (Dipole)
variable {H A : Dipole} {b : Spacing}

def region (a : Spacing) {H : Dipole} (ha : H.Admissible) :=
  sites a H.1 ha.1 ∪ sites a H.2 ha.2

theorem from_windows (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (b : Spacing) (ha : H.Admissible)
    (hd : 0 < δ) (hu : δ < 1) (hh : Comparison ν (region b ha) δ) :
    ∃ E : Finset LatticeBond, ∃ C > (0:ℝ), ∀ (a : Spacing) {A : Infrared.Dipole} (hp : A.Admissible),
      mixedCov ν (Infrared.sample hS z b H) (Infrared.sample hS z a A) ≤
        C * (budget z a hp)^δ * ∑ e ∈ E, (mixedCov ν (bondValue 2 e) (Infrared.sample hS z a A))^(1-δ) := by
  obtain ⟨E,C,hc,h⟩ := hh
  have hi : 0 ≤ budget z b ha := budget_nonneg _ _ _
  refine ⟨E,(1+budget z b ha)*C,mul_pos (by positivity) hc,?_⟩
  intro a A hp
  have hf (i : Site × Site) (hu : i ∈ supportPair b ha) : i.1 ∈ region b ha :=
    Finset.mem_union_left _ (Finset.mem_product.mp hu).1
  have hs (i : Site × Site) (hu : i ∈ supportPair b ha) : i.2 ∈ region b ha :=
    Finset.mem_union_right _ (Finset.mem_product.mp hu).2
  rw [sample_spread hS z b ha,sample_spread hS z a hp]
  have hw := smeared hν hd hu hc (show ChargeBound ν (region b ha) δ E C from h)
    Prod.fst Prod.snd (price z a A) (J := supportPair a hp) (fun _ _ => price_nonneg _ _ hp _)
    Prod.fst Prod.snd (price z b H) hf hs (fun _ _ => price_nonneg _ _ ha _)
  have hz (e : LatticeBond) :
      0 ≤ (mixedCov ν (bondValue 2 e) (spread (supportPair a hp) Prod.fst Prod.snd (price z a A)))^(1-δ) := by
    apply Real.rpow_nonneg
    rw [spread,mixedCov_sum_right]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (price_nonneg z a hp _) (edge_nonneg hν _ _ _)
  refine hw.trans ?_
  rw [← mul_assoc,← mul_assoc]
  have hp' := Real.rpow_nonneg (budget_nonneg z a hp) δ
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hc.le) hp')
    (Finset.sum_nonneg fun e _ => hz e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
