module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Bound

/-! The sum of absolute orientation weights is at most one. Thus passing to real components preserves the uniform row bound at every arity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian

open Filter MeasureTheory QFTInfra.Foundation Spatial
open StatisticalMechanics.PhaseDiagram
open scoped ComplexConjugate Topology
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {R : ℕ} {l : ι → Fin 2} {q : ι → Label} {x : ι → Site} {X : ι → Point 2}
    {α : Type*} {f : Filter α} {v : α → ℕ} {η : ℝ}

theorem phase_norm (i : Fin 2) (b : Bool) : ‖phase i b‖ = 1/2 := by
  unfold phase
  split_ifs <;> simp

variable [DecidableEq ι] [f.NeBot] {A C t : ℝ}

theorem sum_weights (l : ι → Fin 2) : ∑ b, ‖coeff l b‖ = 1 := by
  simp only [coeff,norm_prod,phase_norm,Finset.prod_const,Finset.sum_const,
    Finset.card_univ,Fintype.card_fun,Fintype.card_bool,nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

theorem estimate (h : Limit.Joint ν η f v) (q : ι → Label) (l : ι → Fin 2)
    (hx : Function.Injective X) (hu : ∀ b, Limit.value ν f v (direct q b) X ≤ A) :
    |limit ν f v q l X| ≤ A := by
  unfold limit
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ b, ‖coeff l b‖ * A := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [abs_mul,abs_of_nonneg (Limit.nonneg h _ hx)]
      exact mul_le_mul (Complex.abs_re_le_norm _) (hu b) (Limit.nonneg h _ hx) (norm_nonneg _)
    _ = A := by rw [← Finset.sum_mul,sum_weights,one_mul]

omit [DecidableEq ι] in
theorem scale_side (q : ι → Label) (b : ι → Bool) (u w : ℝ) :
    scale (direct q b) u w = scale q u w := by
  unfold scale
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [direct,side,apply_ite (Label.unit u w),Label.unit_flip]

theorem upper_along (h : Limit.Joint ν η f v) (hc : Scale.Along ν η C f v)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label) (l : ι → Fin 2) (hi : Function.Injective X)
    (hx : Clear X t) :
    let K := C * (((Fintype.card ι:ℝ)+1)/t)^(Long.Profile.gain η)
    |limit ν f v q l X| ≤ scale q (Real.sqrt K) K := by
  exact estimate h q l hi fun b => (Limit.upper_along h hc ht ht' _ hi hx).trans_eq
    (scale_side q b _ _)

theorem upper (h : Limit.Joint ν η f v) (hc : Scale.Control ν η C)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label) (l : ι → Fin 2) (hi : Function.Injective X)
    (hx : Clear X t) :
    let K := C * (((Fintype.card ι:ℝ)+1)/t)^(Long.Profile.gain η)
    |limit ν f v q l X| ≤ scale q (Real.sqrt K) K :=
  upper_along h (hc.along h.selected) ht ht' q l hi hx

theorem ordered_along (h : Limit.Joint ν η f v) (hc : Scale.Along ν η C f v)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label) (l : ι → Fin 2) {j : Fin 3}
    (hx : ∀ i k, i ≠ k → t < |X i j - X k j|) :
    let K := C * (2*Scale.height (Fintype.card ι)/t)^(Long.Profile.gain η)
    |limit ν f v q l X| ≤ scale q (Real.sqrt K) K := by
  have hi : Function.Injective X := by
    intro i k he
    by_contra hn
    exact ht.not_ge (by simpa [he] using (hx i k hn).le)
  exact estimate h q l hi fun b => (Limit.ordered_along h hc ht ht' _ hx).trans_eq
    (scale_side q b _ _)

theorem ordered (h : Limit.Joint ν η f v) (hc : Scale.Control ν η C)
    (ht : 0 < t) (ht' : t ≤ 1) (q : ι → Label) (l : ι → Fin 2) {j : Fin 3}
    (hx : ∀ i k, i ≠ k → t < |X i j - X k j|) :
    let K := C * (2*Scale.height (Fintype.card ι)/t)^(Long.Profile.gain η)
    |limit ν f v q l X| ≤ scale q (Real.sqrt K) K :=
  ordered_along h (hc.along h.selected) ht ht' q l hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Cartesian
end
