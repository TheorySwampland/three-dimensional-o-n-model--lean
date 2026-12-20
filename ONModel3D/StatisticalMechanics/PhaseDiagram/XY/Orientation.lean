module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Square

/-! Propagation from a single square to the entire cubic lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

theorem constant_of_add_step {A : Sort*} (f : Site → A)
    (h : ∀ x (i : Fin 3), f (x + Pi.single i 1) = f x) (x : Site) :
    f x = f 0 := by
  have hz (y : Site) (i : Fin 3) (n : ℤ) : f (y + Pi.single i n) = f y := by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [Pi.single_add,← add_assoc,h,ih]
    | pred n ih =>
      rw [← h _ i,add_assoc,← Pi.single_add,sub_add_cancel,ih]
  have hs (s : Finset (Fin 3)) : f (∑ i ∈ s, Pi.single i (x i)) = f 0 := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]
    | @insert i s hi ih => rw [Finset.sum_insert hi,add_comm,hz,ih]
  have he : (∑ i : Fin 3, Pi.single i (x i)) = x := by
    funext j
    rw [Finset.sum_apply,Finset.sum_pi_single,ite_eq_left (Finset.mem_univ j)]
  exact he ▸ hs Finset.univ

namespace XY

variable {σ τ : SpinConfiguration 2}

private theorem step_ne (x : Site) (i : Fin 3) : x + Pi.single i 1 ≠ x := by
  intro he
  have h := congrFun he i
  simp at h

private theorem square_ne (x : Site) {i j : Fin 3} (hij : i ≠ j) :
    x + Pi.single i 1 + Pi.single j 1 ≠ x := by
  intro he
  have h := congrFun he i
  simp [Pi.single_eq_of_ne hij] at h

private theorem neighbours_ne (x : Site) {i j : Fin 3} (hij : i ≠ j) :
    x + Pi.single i 1 ≠ x + Pi.single j 1 := by
  intro he
  have h := congrFun he i
  simp [Pi.single_eq_of_ne hij] at h

theorem SquareRegular.outgoing (hr : SquareRegular σ) (he : bondField 2 τ = bondField 2 σ)
    (x : Site) (i j : Fin 3) :
    Same σ τ x (x + Pi.single i 1) ↔ Same σ τ x (x + Pi.single j 1) := by
  by_cases hij : i = j
  · rw [hij]
  have h := matches_of_bondField he
  apply hr.same_iff (step_ne x i) (step_ne x j) (square_ne x hij) (h x i) (h x j)
    (h (x + Pi.single i 1) j)
  rw [add_right_comm x]
  exact h _ _

theorem SquareRegular.around_corner (hr : SquareRegular σ) (he : bondField 2 τ = bondField 2 σ)
    (x : Site) {i j : Fin 3} (hij : i ≠ j) :
    Same σ τ x (x + Pi.single i 1) ↔
      Same σ τ (x + Pi.single i 1) (x + Pi.single i 1 + Pi.single j 1) := by
  rw [same_rev]
  have h := matches_of_bondField he
  apply hr.same_iff (step_ne x i).symm (step_ne _ j) (neighbours_ne x hij.symm)
    (h x i).rev (h _ j) (h x j)
  rw [add_right_comm x]
  exact (h _ i).rev

theorem SquareRegular.uniform (hr : SquareRegular σ) (he : bondField 2 τ = bondField 2 σ)
    (x : Site) (i : Fin 3) :
    Same σ τ x (x + Pi.single i 1) ↔ Same σ τ 0 (0 + Pi.single (0 : Fin 3) 1) := by
  let f := fun y : Site => Same σ τ y (y + Pi.single (0 : Fin 3) 1)
  have h (y : Site) (k : Fin 3) : f (y + Pi.single k 1) = f y := by
    obtain ⟨j,hj⟩ := exists_ne k
    apply propext
    exact ((hr.outgoing he y 0 k).trans
      ((hr.around_corner he y hj.symm).trans (hr.outgoing he _ j 0))).symm
  exact (hr.outgoing he x i 0).trans (iff_of_eq (constant_of_add_step f h x))

theorem SquareRegular.dichotomy (hr : SquareRegular σ) (he : bondField 2 τ = bondField 2 σ) :
    (∀ x (i : Fin 3), ratio τ x (x + Pi.single i 1) = ratio σ x (x + Pi.single i 1)) ∨
    (∀ x (i : Fin 3), ratio τ x (x + Pi.single i 1) = (ratio σ x (x + Pi.single i 1))⁻¹) := by
  by_cases hs : Same σ τ 0 (0 + Pi.single (0 : Fin 3) 1)
  · exact .inl fun x i => (hr.uniform he x i).mpr hs
  · exact .inr fun x i => (matches_of_bondField he x i).inv_of_not_same
      (fun h => hs ((hr.uniform he x i).mp h))


def spinConjugation : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 :=
  (complexCoord.trans Complex.conjLIE).trans complexCoord.symm

theorem point_conjugation (s : Spin 2) :
    point (rotateSpin spinConjugation s) = (point s)⁻¹ := by
  apply Circle.ext
  rw [Circle.coe_inv_eq_conj]
  exact complexCoord.apply_symm_apply (Complex.conjLIE (complexCoord s.val))

theorem common_multiplier {u v : Site → Circle}
    (h : ∀ x (i : Fin 3), u x / u (x + Pi.single i 1) = v x / v (x + Pi.single i 1)) :
    ∃ a : Circle, ∀ x, u x = a * v x := by
  have hc (x : Site) (i : Fin 3) :
      u (x + Pi.single i 1) / v (x + Pi.single i 1) = u x / v x := by
    apply Eq.symm
    apply div_eq_div_iff_mul_eq_mul.mpr
    exact (div_eq_div_iff_mul_eq_mul.mp (h x i)).trans (mul_comm _ _)
  exact ⟨u 0 / v 0,fun x => div_eq_iff_eq_mul.mp
    (constant_of_add_step (fun y => u y / v y) hc x)⟩

theorem SquareRegular.recover (hr : SquareRegular σ) (he : bondField 2 τ = bondField 2 σ) :
    ∃ U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2, rotateConfig U σ = τ := by
  rcases hr.dichotomy he with h | h
  · obtain ⟨a,ha⟩ := common_multiplier (u := fun x => point (τ x))
      (v := fun x => point (σ x)) h
    refine ⟨spinMul a,funext fun x => point.injective ?_⟩
    exact (point_rotate a (σ x)).trans (ha x).symm
  · obtain ⟨a,ha⟩ := common_multiplier (u := fun x => point (τ x))
      (v := fun x => (point (σ x))⁻¹) (fun x i => (h x i).trans (inv_div' _ _))
    refine ⟨spinConjugation.trans (spinMul a),funext fun x => point.injective ?_⟩
    change point (rotateSpin (spinMul a) (rotateSpin spinConjugation (σ x))) = _
    rw [point_rotate,point_conjugation]
    exact (ha x).symm

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
