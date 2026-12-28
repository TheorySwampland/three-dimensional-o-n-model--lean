module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Divergence

/-!
# Traceless spin-two multiplets and their divergence

The coordinate rotations determine the full infinitesimal law.
Contracting a tensor column with the flux rotation contributes
two from the first index and one from the second index.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {B : Form E} {A : Action E}
    {x a b c e : E}

variable {L : Submodule ℝ E} {U : Fin 3 → Fin 3 → E}

structure Multiplet (A : Action E) (L : Submodule ℝ E) (U : Fin 3 → Fin 3 → E) : Prop where
  closed : ∀ i j, U i j ∈ L
  symmetric : ∀ i j, U i j = U j i
  trace : ∑ i, U i i = 0
  rotate : ∀ i j k l, A.M i j (U k l) = Spin.rotate U i j k l

theorem Multiplet.coupling (h : Multiplet A L U) (k i : Fin 3) :
    A.coupling (fun j => U j k) i = (3:ℝ) • U i k := by
  simp only [Action.coupling, h.rotate, Spin.rotate, ite_true,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, h.trace, ite_self]
  rw [h.symmetric k i]
  module

theorem Multiplet.conserved (h : Multiplet A L U) (hb : A.Radial B) (hl : A.Law)
    (hp : ∀ x ∈ L, A.Primary 3 x) (k : Fin 3) :
    A.divergence (fun i => U i k) = 0 :=
  hb.divergence_zero hl (fun i => hp _ (h.closed i k)) (h.coupling k)

theorem Axes.multiplet (h : Axes A x a b c e) (hx : x ∈ L) (ha : a ∈ L)
    (hb : b ∈ L) (hc : c ∈ L) (he : e ∈ L) :
    Multiplet A L (table x a b c e) := by
  refine ⟨?_, table_symm x a b c e, table_trace x a b c e, h.covariant⟩
  intro i j
  fin_cases i <;> fin_cases j
  all_goals
    simp only [table]
    first
    | exact L.add_mem (L.smul_mem _ hx) (L.smul_mem _ he)
    | exact L.smul_mem _ ha
    | exact L.smul_mem _ hb
    | exact L.smul_mem _ hc
    | exact L.smul_mem _ he

def test (U : Fin 3 → Fin 3 → E) (p : Part) := ∑ i, ∑ j, polarization p i j • U i j

theorem test_diagonal (x a b c e : E) :
    test (table x a b c e) .diagonal = x := by
  simp [test, polarization, Fin.sum_univ_three, table]
  module

theorem test_shear (x a b c e : E) :
    test (table x a b c e) .shear = (-1/4 : ℝ) • c := by
  simp [test, polarization, Fin.sum_univ_three, table]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
