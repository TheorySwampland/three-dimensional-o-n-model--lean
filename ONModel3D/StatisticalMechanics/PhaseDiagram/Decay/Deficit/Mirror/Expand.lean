module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Layout
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Pairing

/-! Exact expansion of the signed moment and the component count at fixed depths,
deficit-mirror.md, L3–L4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory
open Table.Partition (expo)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

namespace Layout

variable {B f g W R k K : ℕ} {ε b : ℝ} {A : Layout B f}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Sum over the chosen layer of every occurrence of the overlap. -/
theorem Good.expand (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
    (n : ℕ) (σ : SpinConfiguration N) :
    paired i j ν R A.p A.V A.u A.c A.H σ * overlap i j ν R K A.p A.S A.w A.E A.a σ ^ n =
      ∑ r : Fin n → Fin B, A.draw i j ν R K r σ := by
  rw [overlap_sum, Fintype.sum_pow, mul_sum]
  exact sum_congr rfl fun r _ => (experiment_eq hr h.row h.full (A.S ∘ r)
    (A.w ∘ r) (A.E ∘ r) A.a σ).symm

theorem draw_continuous {n : ℕ} (r : Fin n → Fin B) : Continuous (A.draw i j ν R K r) :=
  experiment_continuous _ _ _

/-- The exact decomposition into connected components of the labels, with the positions
and translations summed independently within each component. -/
theorem Good.value_eq (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (n : ℕ) :
    A.value i j ν R K n = ∑ r : Fin n → Fin B, expo (A.block i j ν R K r) univ := by
  unfold value
  simp only [h.expand hr]
  rw [integral_finsetSum _ fun r _ => (draw_continuous r).integrable_of_hasCompactSupport
    (.of_compactSpace _)]
  exact sum_congr rfl fun _ _ => experiment_mean hs _ _ _

theorem tag_card (f n : ℕ) : #(univ : Finset (Tag f n)) = f+n := by
  simp [Tag]

/-- The independent weight carried by exceptional labels. -/
def charge (A : Layout B f) (n : ℕ) (z : ℝ) (i : Tag f n) : ℝ :=
  if i ∈ A.except n then z else 1

theorem prod_charge (A : Layout B f) (n : ℕ) (z : ℝ) (D : Finset (Tag f n)) :
    ∏ i ∈ D, A.charge n z i = z ^ #(D ∩ A.except n) := by
  simp only [charge, prod_ite, prod_const, one_pow, mul_one]
  rw [show D.filter (· ∈ A.except n) = D ∩ A.except n by ext; simp]

/-- Normalized component estimates suffice. There are `B^n` assignments of depths. -/
theorem Good.of_blocks (h : A.Good g W R k K ε b) (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) {n : ℕ} {P θ z : ℝ}
    (hP : 1 ≤ P) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1/9) (hm : ((f+n:ℕ):ℝ) * θ ≤ 1) (hz : 0 ≤ z)
    (hc : ∀ r : Fin n → Fin B, ∀ D : Finset (Tag f n), D.Nonempty →
      |A.block i j ν R K r D| ≤ share P θ (#D-1) * z ^ #(D ∩ A.except n)) :
    |A.value i j ν R K n| ≤ (B:ℝ)^n * ((3*P)^(f+n) * half (f+n) * z^#A.T) := by
  have h₁ (r : Fin n → Fin B) :
      |expo (A.block i j ν R K r) univ| ≤ (3*P)^(f+n) * half (f+n) * z^#A.T := by
    have hd (D : Finset (Tag f n)) (_ : D ⊆ univ) (hne : D.Nonempty) :
        |A.block i j ν R K r D| ≤ share P θ (#D - 1) * ∏ i ∈ D, A.charge n z i := by
      rw [prod_charge]
      exact hc r D hne
    have hq (l : Tag f n) : 0 ≤ A.charge n z l := by unfold charge; split <;> positivity
    have hl := component_count hP hθ hθ' hm hq hd univ subset_rfl (tag_card f n).le
    rwa [prod_charge, univ_inter, except_card, tag_card] at hl
  rw [h.value_eq hr hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun r _ => h₁ r).trans_eq ?_)
  rw [nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]

end Layout

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
