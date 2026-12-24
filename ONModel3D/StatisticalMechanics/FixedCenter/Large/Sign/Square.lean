module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Table

/-! The square of the conditional drift, uniform-phase-diagram/center/sign.md, (5).
The visible couplings are part of one visible action, so that they enter
through its second derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign

open MeasureTheory MvPolynomial LeeYang PhaseDiagram
open Projection (Poly ev visible outside mem_outside ev_add ev_sub ev_mul ev_sum ev_C ev_X visible_X
  visible_pderiv)

variable {I : Type} [Fintype I] [DecidableEq I] {N : ℕ+} {a : Fin N} {V ψ : Poly I N}
  {A : I → I → ℝ} {c : I → ℝ}

/-- The visible gradient of a polynomial. -/
def grad (ψ : Poly I N) (i : I) (k : Fin N) : Poly I N := pderiv (i, k) ψ

omit [Fintype I] [DecidableEq I] in
theorem grad_visible (hψ : ψ ∈ visible I a a) (i : I) (k : Fin N) : grad ψ i k ∈ visible I a a :=
  visible_pderiv hψ _

omit [Fintype I] in
theorem pderiv_coord (i j : I) (k l : Fin N) :
    pderiv (i, k) (X (j, l) : Poly I N) = if j = i ∧ l = k then 1 else 0 := by
  rw [pderiv_X, Pi.single_apply]
  simp only [Prod.mk.injEq]

theorem sum_coord (i : I) {k : Fin N} (hk : k ∈ outside a a) (r : I → ℝ)
    (w : I → Fin N → Poly I N) :
    ∑ j, ∑ l ∈ outside a a, C (r j) * (pderiv (i, k) (X (j, l) : Poly I N) * w j l) =
      C (r i) * w i k := by
  simp only [pderiv_coord]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [hl]
  · exact fun h => (h hk).elim
  · intro j _ hj
    simp [hj]
  · exact fun h => (h (Finset.mem_univ i)).elim

theorem pderiv_height (i : I) {k : Fin N} (hk : k ∈ outside a a) (w : I → Fin N → Poly I N) :
    pderiv (i, k) (height a c w) =
      C (c i) * w i k + height a c fun j l => pderiv (i, k) (w j l) := by
  rw [← sum_coord i hk, height, height, ← Finset.sum_add_distrib, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pderiv_C_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem pderiv_gain (i j : I) {k : Fin N} (hk : k ∈ outside a a) (w : I → Fin N → Poly I N) :
    pderiv (i, k) (gain a A V w j) = gain a A V (fun j l => pderiv (i, k) (w j l)) j +
      ∑ l ∈ outside a a, w j l * pderiv (i, k) (pderiv (j, l) V) - C (A j i) * w i k := by
  rw [← sum_coord i hk, gain, gain, map_sub, map_sum, map_sum]
  have h1 : ∑ l ∈ outside a a, pderiv (i, k) (pderiv (j, l) (w j l) + w j l * pderiv (j, l) V) =
      ∑ l ∈ outside a a, (pderiv (j, l) (pderiv (i, k) (w j l)) +
        pderiv (i, k) (w j l) * pderiv (j, l) V) +
          ∑ l ∈ outside a a, w j l * pderiv (i, k) (pderiv (j, l) V) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_comm (i, k) (j, l) (w j l)]
    ring
  have h2 : ∑ m, pderiv (i, k) (C (A j m) * ∑ l ∈ outside a a, X (m, l) * w m l) =
      ∑ m, C (A j m) * ∑ l ∈ outside a a, X (m, l) * pderiv (i, k) (w m l) +
        ∑ m, ∑ l ∈ outside a a, C (A j m) * (pderiv (i, k) (X (m, l) : Poly I N) * w m l) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pderiv_C_mul, map_sum, ← Finset.mul_sum, ← mul_add,
      ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  rw [h1, h2]
  ring

/-- The form of the second derivatives of the action. -/
def bend (a : Fin N) (V : Poly I N) (w : I → Fin N → Poly I N) (i j : I) (k : Fin N) : Poly I N :=
  w i k * ∑ l ∈ outside a a, w j l * pderiv (i, k) (pderiv (j, l) V)

/-- Equation (5) before the last term is completed to a square. -/
theorem square_identity (M : Table A c) (hs : ∀ i j, A i j = A j i) (hV : V ∈ visible I a a)
    (hψ : ψ ∈ visible I a a) :
    reading a V (mass A) (height a c (grad ψ) * height a c (grad ψ)) -
      ∑ j, reading a V (first A c j) (height a c (grad ψ) * gain a A V (grad ψ) j) -
      ∑ j, (reading a V (first A c j) (gain a A V (grad ψ) j * height a c (grad ψ)) -
        ∑ i, reading a V (M.entry i j) (gain a A V (grad ψ) j * gain a A V (grad ψ) i)) =
    ∑ i, ∑ k ∈ outside a a, (c i * reading a V (first A c i) (grad ψ i k * grad ψ i k) +
      ∑ j, (A j i * reading a V (M.entry i j) (grad ψ i k * grad ψ i k) -
        reading a V (M.entry i j) (bend a V (grad ψ) i j k)) +
      ∑ j, ∑ l ∈ outside a a, reading a V (M.entry j i)
        (pderiv (i, k) (grad ψ j l) * pderiv (i, k) (grad ψ j l))) := by
  let w := grad ψ
  have hw : ∀ i k, w i k ∈ visible I a a := grad_visible hψ
  have hn := fun i => continuous_first (A := A) (c := c) i
  have t1 := part hs hn continuous_mass (flow_first hs hV) hw (height_visible (c := c) hw)
  have t2 (j : I) := part hs (fun i => M.continuous_entry i j) (hn j) (fun i => M.flow hV i j) hw
    (gain_visible (A := A) hV hw j)
  have t3 (i : I) (k : Fin N) := part hs (fun m => M.continuous_entry m i) (hn i)
    (fun m => M.flow hV m i) (w := fun j l => pderiv (i, k) (w j l))
      (fun j l => visible_pderiv (hw j l) _) (hw i k)
  have t4 : ∑ j, ∑ i, ∑ k ∈ outside a a,
      reading a V (M.entry i j) (w i k * pderiv (i, k) (gain a A V w j)) =
        ∑ i, ∑ k ∈ outside a a, ∑ j,
          reading a V (M.entry i j) (w i k * pderiv (i, k) (gain a A V w j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [← t1, Finset.sum_congr rfl fun j _ => (t2 j).symm, t4, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have e1 : reading a V (first A c i) (w i k * pderiv (i, k) (height a c w)) =
      c i * reading a V (first A c i) (w i k * w i k) +
        reading a V (first A c i) (w i k * height a c fun j l => pderiv (i, k) (w j l)) := by
    rw [pderiv_height i hk, mul_add, reading_add (hn i), mul_left_comm, reading_const_mul]
  have e2 (j : I) : reading a V (M.entry i j) (w i k * pderiv (i, k) (gain a A V w j)) =
      reading a V (M.entry j i) (w i k * gain a A V (fun j l => pderiv (i, k) (w j l)) j) -
        (A j i * reading a V (M.entry i j) (w i k * w i k) -
          reading a V (M.entry i j) (bend a V w i j k)) := by
    have h1 : w i k * pderiv (i, k) (gain a A V w j) =
        w i k * gain a A V (fun j l => pderiv (i, k) (w j l)) j + bend a V w i j k +
          C (-A j i) * (w i k * w i k) := by
      rw [pderiv_gain i j hk, bend, C_neg]
      ring
    have h2 : reading a V (M.entry j i) (w i k * gain a A V (fun j l => pderiv (i, k) (w j l)) j) =
        reading a V (M.entry i j) (w i k * gain a A V (fun j l => pderiv (i, k) (w j l)) j) :=
      reading_congr fun σ => by rw [M.symm j i _ (abs_hidden_le σ)]
    rw [h1, reading_add (M.continuous_entry i j), reading_add (M.continuous_entry i j),
      reading_const_mul, h2]
    ring
  have e3 : ∑ j, ∑ l ∈ outside a a, reading a V (M.entry j i)
      (pderiv (i, k) (w j l) * pderiv (i, k) (w j l)) =
        ∑ j, ∑ l ∈ outside a a, reading a V (M.entry j i)
          (pderiv (i, k) (w j l) * pderiv (j, l) (w i k)) :=
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by
      rw [show pderiv (j, l) (w i k) = pderiv (i, k) (w j l) from pderiv_comm (j, l) (i, k) ψ]
  change reading a V (first A c i) (w i k * pderiv (i, k) (height a c w)) -
      ∑ j, reading a V (M.entry i j) (w i k * pderiv (i, k) (gain a A V w j)) = 
    c i * reading a V (first A c i) (w i k * w i k) +
      ∑ j, (A j i * reading a V (M.entry i j) (w i k * w i k) -
        reading a V (M.entry i j) (bend a V w i j k)) +
      ∑ j, ∑ l ∈ outside a a, reading a V (M.entry j i)
        (pderiv (i, k) (w j l) * pderiv (i, k) (w j l))
  rw [e1, Finset.sum_congr rfl fun j _ => e2 j, e3, t3 i k, Finset.sum_sub_distrib]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign
end
