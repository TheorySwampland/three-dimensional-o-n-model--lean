module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Delete

/-! Label the positive and negative legs separately. The counts
used by the deletion recursion agree with the physical product of
circle characters, including at repeated sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open NonGaussian Bridge Bridge.Sector
open StatisticalMechanics.PhaseDiagram XY XY.Current

variable {I E : Type} {k : ℕ}

def signal (x y : Fin k → I) : Charge I := ∏ i, evaluation (x i) / evaluation (y i)

theorem signal_apply (x y : Fin k → I) (z : I → Circle) :
    signal x y z = ∏ i, z (x i) / z (y i) := by
  change evalHom z (∏ i, evaluation (x i) / evaluation (y i)) = _
  rw [map_prod]
  rfl

variable [DecidableEq I]

def tally (x : Fin k → I) : I → ℕ := ∑ i, Pi.single (x i) 1

theorem leg {x : Fin k → I} {a : I} (h : tally x a ≠ 0) : ∃ i, x i = a := by
  by_contra! h'
  apply h
  rw [tally,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => Pi.single_eq_of_ne (h' i).symm _

variable [Fintype I]

theorem size (x : Fin k → I) : ∑ a, tally x a = k := by
  simp only [tally,Finset.sum_apply]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

theorem tally_product (x : Fin k → I) :
    monomial evaluation (tally x) = ∏ i, evaluation (x i) := by
  suffices ∀ s : Finset (Fin k),
      monomial evaluation (∑ i ∈ s, Pi.single (x i) 1) = ∏ i ∈ s, evaluation (x i) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [monomial_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,monomial_mul,ih,monomial_single,pow_one]

theorem tally_charge (x y : Fin k → I) :
    monomial evaluation (tally x) / monomial evaluation (tally y) = signal x y := by
  rw [tally_product,tally_product,signal,Finset.prod_div_distrib]

theorem rate_one (x : Fin k → I) {q : I → ℝ} (h : ∀ i, q (x i) = 1) :
    ratePower (Real.sqrt ∘ q) (tally x) = 1 := by
  refine Finset.prod_eq_one fun a _ => ?_
  by_cases ha : tally x a = 0
  · rw [ha,pow_zero]
  obtain ⟨i,rfl⟩ := leg ha
  simp [h]

variable [Fintype E] (g : Graph I E) (o : I)

theorem labels (x y : Fin k → I) {r A D : ℝ} (hr : 0 < r) (hD : 0 ≤ D) (hA : 0 ≤ A)
    (hx : ∀ i, x i ≠ o) (hy : ∀ i, y i ≠ o)
    (h : ∀ i j, r * response g 1 (x i) (y j) ≤ D)
    (ha : ∀ i j, r * (response g 1 (x i) o * response g 1 o (y j)) ≤ A) :
    r^k * fourier g.charge g.coupling (signal x y) ≤
      r^k * fourier g.charge (g.weaken (hold o 0 1)) (signal x y) + A * loss D k := by
  have ht : ∀ i, tally x i ≠ 0 → ∀ j, tally y j ≠ 0 → r * response g 1 i j ≤ D := by
    intro i hi j hj
    obtain ⟨u,rfl⟩ := leg hi
    obtain ⟨v,rfl⟩ := leg hj
    exact h u v
  have hu : ∀ i, tally x i ≠ 0 → ∀ j, tally y j ≠ 0 →
      r * (response g 1 i o * response g 1 o j) ≤ A := by
    intro i hi j hj
    obtain ⟨u,rfl⟩ := leg hi
    obtain ⟨v,rfl⟩ := leg hj
    exact ha u v
  have he := delete g o hr hD hA (size x) (size y) ht hu zero_le_one le_rfl
  rw [show hold o 1 1 = 1 from Function.update_eq_self _ _,residual_one,residual_eq,tally_charge,
    rate_one x (fun i => hold_ne o (hx i) 0 1),rate_one y (fun i => hold_ne o (hy i) 0 1),
    one_mul,one_mul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
