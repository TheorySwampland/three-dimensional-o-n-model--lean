module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Bound

/-! Uniform control of the deterministic weights of all old rows.
The velocity at each site is in mesh units before either comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Posterior Matrix

variable {K : Type} [Fintype K] {y : K → Point 2} {L U : ℝ}

theorem affineCost_bound (p : Part) {d : K → Label → ℝ}
    (hpos : ∀ j, ‖y j‖ ≤ L) (hU : 0 ≤ U) (hc : ∀ j b, d j (0,b) ≤ U) :
    affineCost y (polarization p) d ≤ 9 * Fintype.card K * L * U := by
  have ha : ∀ i j, |polarization p i j| ≤ 1 := by
    intro i j
    cases p <;> fin_cases i <;> fin_cases j <;> norm_num [polarization]
  have hv (j : K) (b : Fin 3) : |(polarization p *ᵥ y j) b| ≤ 3 * L := by
    refine (coord _ b).trans ((mul_bound zero_le_one ha (y j)).trans ?_)
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (hpos j) (by norm_num)
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ =>
      (mul_le_mul_of_nonneg_left (hc j b)
        (abs_nonneg ((polarization p *ᵥ y j) b))).trans
          (mul_le_mul_of_nonneg_right (hv j b) hU)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  ring

variable {ν : Grid.Law} {a B : ℝ} {I : Type} {V : I → Label → Fin 2 → Observable}
    {W : K → Label → Fin 2 → Observable}

theorem speedSq_bound (hV : ∀ i b j, Controlled ν a B (V i b j)) (i : I) (b : Label) :
    speedSq ν V i b ≤ 2 * B := by
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => (hV i b j).sq).trans_eq ?_
  simp

theorem affineSpeed (e : Option K ≃ I) (p : Part)
    (hpos : ∀ j, ‖y j‖ ≤ L) (hB : 0 ≤ B)
    (hV : ∀ i b j, Controlled ν a B (V i b j))
    (hW : ∀ i b j, Controlled ν a B (W i b j)) :
    affineCost y (polarization p) (speedCost ν e V W) ≤
      9 * Fintype.card K * L * (8 * B) := by
  apply affineCost_bound p hpos (by positivity)
  intro j b
  unfold speedCost
  have hh := add_le_add (speedSq_bound hV (e (some j)) (0,b)) (speedSq_bound hW j (0,b))
  exact (mul_le_mul_of_nonneg_left hh zero_le_two).trans_eq (by ring)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Table
end
