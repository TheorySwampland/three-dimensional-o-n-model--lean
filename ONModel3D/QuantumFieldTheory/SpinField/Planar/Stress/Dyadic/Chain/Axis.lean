module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Expansion

/-! # Contraction with the rigid-motion bracket -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

private theorem skew_value (p : Point 2) (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i, ∑ j, f i j * (p ⬝ᵥ (basis i ⨯₃ basis j))) = p ⬝ᵥ skew f := by
  simp [Fin.sum_univ_three, basis, skew, cross_apply, dotProduct]
  ring

private theorem mixed_value (p : Point 2) {T : PairForm} (h : PairChain T) :
    (∑ i, ∑ j, T (axisP i) (axisR j) * (p ⬝ᵥ (basis i ⨯₃ basis j))) =
      p ⬝ᵥ skew (fun i j => T (axisR i) (axisP j)) := by
  rw [Finset.sum_comm, ← skew_value]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h.swap (axisR i) (axisP j), ← cross_anticomm (basis i) (basis j),
    dotProduct_neg, neg_mul_neg]

theorem boundary_bracket {T : PairForm} (h : PairChain T) (p : Probe) :
    value p (boundary T) =
      (∑ a, ∑ b, T (probe a) (probe b) * value p (bracket (probe a) (probe b))) / 2 := by
  have hP (i : Fin 3) : probe (0, i) = axisP i := by simp [probe, axisP, basis]
  have hR (i : Fin 3) : probe (1, i) = axisR i := by simp [probe, axisR, basis]
  have hPP (i j : Fin 3) : value p (bracket (axisP i) (axisP j)) = 0 := by
    simp [value, bracket, axisP]
  have hPR (i j : Fin 3) : value p (bracket (axisP i) (axisR j)) =
      p.1 ⬝ᵥ (basis i ⨯₃ basis j) := by
    simp [value, bracket, axisP, axisR]
  have hRP (i j : Fin 3) : value p (bracket (axisR i) (axisP j)) =
      p.1 ⬝ᵥ (basis i ⨯₃ basis j) := by
    simp [value, bracket, axisP, axisR]
  have hRR (i j : Fin 3) : value p (bracket (axisR i) (axisR j)) =
      p.2 ⬝ᵥ (basis i ⨯₃ basis j) := by
    simp [value, bracket, axisR]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib, hP, hR, hPP,
    hPR, hRP, hRR, mul_zero, Finset.sum_const_zero, zero_add]
  rw [mixed_value p.1 h, skew_value, skew_value]
  simp only [value, boundary, dotProduct_smul, smul_eq_mul]
  ring

private theorem section_bracket {T : TripleForm} (h : TripleChain T) (p q : Probe) :
    value p (boundary (fun a b => T a b q)) =
      (∑ a, ∑ b, ∑ c, T (probe a) (probe b) (probe c) *
        (value p (bracket (probe a) (probe b)) * value q (probe c))) / 2 := by
  rw [boundary_bracket (h.initial q)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [h.last (probe a) (probe b) q, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => by ring

theorem face_bracket {T : TripleForm} (h : TripleChain T) (p q : Probe) :
    faceBoundary T p q =
      (∑ a, ∑ b, ∑ c, T (probe a) (probe b) (probe c) *
        (value p (bracket (probe a) (probe b)) * value q (probe c) -
          value p (probe c) * value q (bracket (probe a) (probe b)))) / 2 := by
  rw [faceBoundary, section_bracket h, section_bracket h, ← sub_div]
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
