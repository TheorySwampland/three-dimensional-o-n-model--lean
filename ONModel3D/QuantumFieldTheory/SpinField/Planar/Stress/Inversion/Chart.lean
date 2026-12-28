module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Translation
import UniqueCFT.Conformal.LowOrderInversion

/-! Isolating the shrinking pair. At a fixed number of spectator stresses
the induction gives both inversion identities needed to transform the
pair with its disconnected term subtracted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word)
open UniqueCFT.Kelvin (inv_bijective inv_smooth)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ} {n : ℕ}
    {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n} {x a b p q : Point 2}

/-- A translation before inversion and a second translation afterwards. -/
def chart (a b p : Point 2) := inversion (p + a) + b

def shift (a : Point 2) (y : Config 2 n) : Config 2 n := fun i => y i + a

theorem shift_cons (a p : Point 2) (y : Config 2 n) :
    shift a (Fin.cons p y) = Fin.cons (p + a) (shift a y) := by
  funext i
  cases i using Fin.cases <;> simp [shift]

theorem chart_injective (a b : Point 2) : Function.Injective (chart a b) := by
  intro p q h
  exact add_right_cancel (inv_bijective.1 (add_right_cancel h))

theorem chart_continuous (hp : p + a ≠ 0) (b : Point 2) : ContinuousAt (chart a b) p := by
  have hc : ContinuousAt (inversion (d := 2)) (p + a) := (inv_smooth hp).continuousAt
  exact (hc.comp (f := fun z => z + a) (x := p) (continuousAt_id.add continuousAt_const)).add
    continuousAt_const

theorem shifted_inverts
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l) (hi : Inverts G Δ l)
    (hy : Function.Injective y) (hn : ∀ j, y j + a ≠ 0) (b : Point 2) :
    G n (reflected l (shift a y)) (chart a b ∘ y) = factor Δ l (shift a y) * G n l y := by
  have hs : Function.Injective (shift a y) := fun _ _ h => hy (add_right_cancel h)
  have hsi : Function.Injective (inversion ∘ shift a y) :=
    (show Function.Injective (inversion (d := 2)) from inv_bijective.1).comp hs
  have he := ht n (reflected l (shift a y)) _ hsi b
  rw [hi _ hs hn, show G n l (shift a y) = G n l y from ht _ _ _ hy a] at he
  exact he

def magnification (Δ : ℝ) (a p q : Point 2) : ℝ :=
  (radius (p + a) * radius (q + a)) ^ (2 * Δ)

theorem magnification_pos (hp : p + a ≠ 0) (hq : q + a ≠ 0) (Δ : ℝ) :
    0 < magnification Δ a p q :=
  Real.rpow_pos_of_pos (mul_pos (radius_pos hp) (radius_pos hq)) _

theorem factor_pos (l : Fin n → Fin 2 ⊕ Tensor) (hn : ∀ i, y i ≠ 0) (Δ : ℝ) :
    0 < factor Δ l y := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (radius_pos (hn i)) _

private theorem chart_power (hp : p + a ≠ 0) (hq : q + a ≠ 0) (b : Point 2) (Δ : ℝ) :
    power Δ (chart a b p) (chart a b q) = magnification Δ a p q * power Δ p q := by
  have hrp := radius_pos hp
  have hrq := radius_pos hq
  have hinv : radius (inversion (p + a) - inversion (q + a)) =
      radius ((p + a) - (q + a)) / (radius (p + a) * radius (q + a)) :=
    UniqueCFT.radius_sub_inversion hp hq
  rw [power, chart, chart, add_sub_add_right_eq_sub, hinv, add_sub_add_right_eq_sub,
    Real.div_rpow (show 0 ≤ radius (p - q) from Real.sqrt_nonneg _) (mul_pos hrp hrq).le,
    neg_mul, Real.rpow_neg (mul_pos hrp hrq).le, div_inv_eq_mul, mul_comm]
  rw [power, neg_mul, magnification]

/-- One real spin component, with the full spectator word retained. -/
def connected (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (i : Fin 2) (p q : Point 2) : ℝ :=
  G (n + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) l)) (Fin.cons p (Fin.cons q y)) -
    power Δ p q * G n l y

theorem connected_chart
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : Inverts G Δ l) (i : Fin 2)
    (hip : Inverts G Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (hd : Function.Injective (Fin.cons p (Fin.cons q y))) (hp : p + a ≠ 0) (hq : q + a ≠ 0)
    (hn : ∀ j, y j + a ≠ 0) (b : Point 2) :
    connected G Δ (reflected l (shift a y)) (chart a b ∘ y) i (chart a b p) (chart a b q) =
      magnification Δ a p q * factor Δ l (shift a y) * connected G Δ l y i p q := by
  have hy := (Fin.cons_injective_iff.mp (Fin.cons_injective_iff.mp hd).2).2
  have hn' : ∀ j, (Fin.cons p (Fin.cons q y) : Config 2 (n + 2)) j + a ≠ 0 := by
    intro j
    cases j using Fin.cases with
    | zero => exact hp
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hq
      | succ j => exact hn j
  have hh := shifted_inverts ht hip hd hn' b
  rw [shift_cons, shift_cons, reflected_cons, reflected_cons, Fin.comp_cons, Fin.comp_cons] at hh
  have hf : factor Δ (Fin.cons (.inl i) (Fin.cons (.inl i) l))
      (Fin.cons (p + a) (Fin.cons (q + a) (shift a y))) =
      magnification Δ a p q * factor Δ l (shift a y) := by
    rw [magnification, Real.mul_rpow (radius_pos hp).le (radius_pos hq).le]
    simp only [factor, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, dimension, mul_assoc]
  rw [hf] at hh
  simp only [transform] at hh
  rw [connected, hh, chart_power hp hq, shifted_inverts ht hi hy hn, connected]
  ring

theorem isolate (hx : Function.Injective (Fin.cons x y)) :
    ∃ a b : Point 2, x + a ≠ 0 ∧ (∀ i, y i + a ≠ 0) ∧
      chart a b x 0 < 0 ∧ ∀ i, 0 < chart a b (y i) 0 := by
  have hd : QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.IsSeparated ![x] y := by
    obtain ⟨hn, hi⟩ := Fin.cons_injective_iff.mp hx
    refine StressTensor.separated_iff.mpr ⟨Function.injective_of_subsingleton _, hi, ?_⟩
    intro i j he
    fin_cases i
    exact hn ⟨j, he.symm⟩
  obtain ⟨a, b, hp, _, hy, hneg, _, hpos⟩ := StressTensor.Conservation.isolate
    (p := (Fin.elim0 : Config 2 0)) hd
  exact ⟨a, b, hp, hy, hneg, hpos⟩

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
