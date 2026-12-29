module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Chain.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Tuple

/-! The stress coefficient in the polar and angular frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open QFTInfra.Foundation Stress Stress.Fixed.Construction.Mesh Matrix

open Chain

private theorem sum_slot (f : Probe → ℝ) (h : ∀ a b, f (a + b) = f a + f b)
    (p : Label → Probe) : ∑ i, f (p i) = f (∑ i, p i) := by
  exact (map_sum (AddMonoidHom.mk' f h) p Finset.univ).symm

private theorem moment_plus (a b : Point 2) (p q : Probe) :
    moment a b (p+q) = moment a b p + moment a b q := by
  simp only [moment, Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
  abel

private theorem pair_sum (A : Tensor) (x y : Point 2) (p q : Label → Probe) :
    (∑ i, ∑ j, pair A x y (p i) (q j)) = pair A x y (∑ i, p i) (∑ j, q j) := by
  have he (s : Probe) : (∑ j, pair A x y s (q j)) = pair A x y s (∑ j, q j) := by
    refine sum_slot (pair A x y s) ?_ q
    intro a b
    simp only [pair, Prod.fst_add, moment_plus, map_add, dotProduct_add, add_dotProduct]
    ring
  simp_rw [he]
  refine sum_slot (fun a => pair A x y a (∑ j, q j)) ?_ p
  intro a b
  simp only [pair, Prod.fst_add, moment_plus, map_add, dotProduct_add, add_dotProduct]
  ring

private theorem triangle_sum (A : Tensor) (x : Fin 3 → Point 2) (p q r : Label → Probe) :
    (∑ i, ∑ j, ∑ k, triangle A x ![p i, q j, r k]) =
      triangle A x ![∑ i, p i, ∑ j, q j, ∑ k, r k] := by
  have last (a b c : Probe) : ![a,b,c] 2 = c := rfl
  have he (s t : Probe) : (∑ k, triangle A x ![s,t,r k]) =
      triangle A x ![s,t,∑ k, r k] := by
    refine sum_slot (fun a => triangle A x ![s,t,a]) ?_ r
    intro a b
    simp only [triangle, edge, vertex, Matrix.cons_val_zero, Matrix.cons_val_one,
      last, Prod.fst_add, moment_plus, dotProduct_add, add_dotProduct]
    ring
  have hd (s u : Probe) : (∑ j, triangle A x ![s,q j,u]) =
      triangle A x ![s,∑ j, q j,u] := by
    refine sum_slot (fun a => triangle A x ![s,a,u]) ?_ q
    intro a b
    simp only [triangle, edge, vertex, Matrix.cons_val_zero, Matrix.cons_val_one,
      last, Prod.fst_add, moment_plus, dotProduct_add, add_dotProduct]
    ring
  simp_rw [he, hd]
  refine sum_slot (fun a => triangle A x ![a,∑ j, q j,∑ k, r k]) ?_ p
  intro a b
  simp only [triangle, edge, vertex, Matrix.cons_val_zero, Matrix.cons_val_one,
    last, Prod.fst_add, moment_plus, dotProduct_add, add_dotProduct]
  ring

private theorem frame_sum (Q : Tensor) (c : Label) :
    (∑ b, frame Q b c • probe b) = turn Qᵀ (probe c) := by
  rw [frame_probe]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b.1 = c.1
  · simp [frame, h]
  simp [frame, h, Ne.symm h]

theorem frame_weight {Q : Tensor} (hQ : Qᵀ * Q = 1) (n : ℕ) (A : Tensor)
    (x : Fin n → Point 2) (c : Fin n → Label) :
    (∑ b : Fin n → Label, (∏ i, frame Q (b i) (c i)) * Chain.weight n A x b) =
      Chain.weight n (Q*A*Qᵀ) (fun i => Q *ᵥ x i) c := by
  have ht : Qᵀᵀ * Qᵀ = 1 := by rw [transpose_transpose]; exact mul_eq_one_comm.mp hQ
  have ha : Qᵀ * (Q*A*Qᵀ) * Qᵀᵀ = A := by
    rw [transpose_transpose, ← mul_assoc, ← mul_assoc, hQ, one_mul, mul_assoc, hQ, mul_one]
  have hx (i) : Qᵀ *ᵥ (Q *ᵥ x i) = x i := by
    rw [mulVec_mulVec, hQ, one_mulVec]
  by_cases h₂ : n = 2
  · subst n
    rw [weight_two, ← turn_pair ht, ha, hx, hx, ← frame_sum, ← frame_sum, ← pair_sum, tuple_two]
    simp only [weight_two, smul_pair, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases h₃ : n = 3
  · subst n
    rw [weight_three, ← turn_triangle ht, ha, show (fun i => Qᵀ *ᵥ (Q *ᵥ x i)) = x from
      funext hx]
    have he : turn Qᵀ ∘ (probe ∘ c) =
        ![∑ b, frame Q b (c 0) • probe b, ∑ b, frame Q b (c 1) • probe b,
          ∑ b, frame Q b (c 2) • probe b] := by
      funext i
      fin_cases i <;> simp [frame_sum]
    rw [he, ← triangle_sum, tuple_three]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [weight_three, ← smul_triangle]
    congr 1
    funext a
    fin_cases a <;> rfl
  simp only [weight_zero h₂ h₃, mul_zero, Finset.sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
