module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Limit

/-! Combining a finite family of separated deletion groups in a row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Door
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

variable {β : ℝ}

variable {ι : Type} {D : ι → Finset LatticeBond} {A : ι → Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {C : ℝ}

private theorem disjoint_union {α : Type} [DecidableEq α] {U : ι → Finset α}
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) {i : ι} {s : Finset ι} (hi : i ∉ s) :
    Disjoint (U i) (s.biUnion U) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp hy
  exact Finset.disjoint_left.mp (hd (fun h : i = j => hi (h.symm ▸ hj))) hx hj'

theorem prod_tilt (hd : Pairwise fun i j => Disjoint (D i) (D j)) (s : Finset ι)
    (σ : SpinConfiguration 2) : (∏ i ∈ s, tilt β (D i) σ) = tilt β (s.biUnion D) σ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.biUnion_insert, tilt_union (disjoint_union hd hi)]

theorem prod_mass_le (hν : Row β ν)
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (s : Finset ι) :
    (∏ i ∈ s, mass β ν (D i)) ≤ mass β ν (s.biUnion D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.biUnion_insert]
    exact (mul_le_mul_of_nonneg_left ih (mass_pos ν _).le).trans
      (mass_lower hν (disjoint_union hd hi))

theorem integral_prod_factor (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (s : Finset ι) :
    (∫ σ, ∏ i ∈ s, factor β ν (D i) σ ∂ν.toMeasure) =
      mass β ν (s.biUnion D) / ∏ i ∈ s, mass β ν (D i) := by
  simp only [factor, Finset.prod_div_distrib, prod_tilt hd, integral_div, mass]

theorem one_le_integral_prod_factor [Fintype ι] (hν : Row β ν)
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) :
    1 ≤ ∫ σ, ∏ i, factor β ν (D i) σ ∂ν.toMeasure := by
  rw [integral_prod_factor ν hd, one_le_div (Finset.prod_pos (fun _ _ => mass_pos ν _))]
  exact prod_mass_le hν hd _

theorem mass_le_prod (hν : Row β ν)
    (ha : ∀ k, ∀ e ∈ D k, e.1 ∈ A k ∧ target e ∈ A k)
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hc : ∀ (i : ι) (t : Finset ι), i ∉ t → ∀ Ω, Angle.UniformCross Ω (A i) (t.biUnion A) C)
    (s : Finset ι) :
    mass β ν (s.biUnion D) ≤ Real.exp (2 * C) ^ s.card * ∏ i ∈ s, mass β ν (D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs (e) (he : e ∈ s.biUnion D) : e.1 ∈ s.biUnion A ∧ target e ∈ s.biUnion A := by
      obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp he
      exact ⟨Finset.mem_biUnion.mpr ⟨j,hj,(ha j e hj').1⟩,
        Finset.mem_biUnion.mpr ⟨j,hj,(ha j e hj').2⟩⟩
    rw [Finset.biUnion_insert, Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    refine (mass_upper hν (ha i) hs (disjoint_union hd hi) (hc i s hi)).trans ?_
    exact (mul_le_mul_of_nonneg_left ih
      (mul_pos (Real.exp_pos _) (mass_pos ν _)).le).trans_eq (mul_mul_mul_comm _ _ _ _)

theorem integral_prod_factor_le (hν : Row β ν)
    (ha : ∀ k, ∀ e ∈ D k, e.1 ∈ A k ∧ target e ∈ A k)
    (hd : Pairwise fun i j => Disjoint (A i) (A j))
    (hc : ∀ (i : ι) (t : Finset ι), i ∉ t → ∀ Ω, Angle.UniformCross Ω (A i) (t.biUnion A) C)
    (s : Finset ι) :
    (∫ σ, ∏ i ∈ s, factor β ν (D i) σ ∂ν.toMeasure) ≤ Real.exp (2 * C) ^ s.card := by
  have he : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j h
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      Finset.disjoint_left.mp (hd h) (ha i _ hi).1 (ha j _ hj).1
  rw [integral_prod_factor ν he, div_le_iff₀ (Finset.prod_pos (fun _ _ => mass_pos ν _))]
  exact mass_le_prod hν ha hd hc _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door
end
