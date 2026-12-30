module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Upper
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Improve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The final clump bounds supply the exact ring comparison used
at every washing round. The common scale power and the range of
spatial exponents precede the moment order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Filter Finset Reference
open Recovery.Letter (Word)
open Real (sqrt)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {p q : Letters A} {m n R K : ℕ} {b : Bands K} {T : Word A m → ℝ}
    {θ δ η B E : ℝ}

/-- Each candidate band has four signed tests. -/
theorem clean_total
    (hc : both p q (box R) (crowd p q T θ δ n K b.gap) ≤ E)
    (ha : ∀ z ∈ box n, ∀ j e, both p q (box R) (occurs p q T θ δ η b z j e) ≤ B) :
    (∑ x : Word A R with ¬ clean p q T n θ δ η b x, entries p (box R) x) +
      (∑ x : Word A R with ¬ clean p q T n θ δ η b x, entries q (box R) x) ≤
    E + (box n).card * (((K : ℝ)^2 + 1) * (4*B)) := by
  refine (clean_cost p q T θ δ η n R b).trans (add_le_add hc ?_)
  refine (sum_le_sum (fun z hz => sum_le_sum fun j _ =>
    sum_le_sum fun e _ => ha z hz j e)).trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  ring

theorem thin_of_tests {g ε C : ℝ} {K M : ℕ} (hg : 0 < g) (hg' : g ≤ 1/40)
    (hε : 0 < ε) (hC : 0 ≤ C) (hM : 1 ≤ M) :
    ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
    ∀ τ : ℝ, 0 ≤ τ → τ ≤ g/2 →
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {p q : Letters A} {m n r R : ℕ} {T : Word A m → ℝ} {θ η E : ℝ} {b : Bands K},
      (∀ S x, 0 < entries p S x) → (∀ S x, 0 < entries q S x) →
      r ≤ R → ((box n).card : ℝ) ≤ C*d^(-(1/10:ℝ)) →
      r + m + 2 * b.span * (2*K) + 2 * b.span * (2*K) ≤ n →
      Signed p q m r n R 2 θ (signedSum T n) η E → η ≤ d → E ≤ d^(6*(M:ℝ)) →
      both p q (box R) (crowd p q T θ (sqrt d) n K b.gap) ≤ d^(6*(M:ℝ)) →
      (∀ z ∈ box n, ∀ j e, both p q (box R) (occurs p q T θ (sqrt d) (4*d^g) b z j e)
        ≤ C*d^(8*(M:ℝ))) →
      Thin p q r R (ringEvent p q r R (d^(τ+ε)/4)) (d^τ/2) (d^(5*(M:ℝ))) := by
  let C' := max C (((K:ℝ)^2+1)*(4*C))
  have hc : C ≤ C' := le_max_left _ _
  obtain ⟨δ,hδ,hδ',h⟩ := thin_power (K := K) hg hg' hε (hC.trans hc) hM
  refine ⟨δ,hδ,hδ',?_⟩
  intro d hd hdδ τ hτ hτ' A _ _ _ _ p q m n r R T θ η E b hp hq hr hv hroom hs hη hE hbad halarm
  have hv' := hv.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hd.le _))
  obtain ⟨ht, ht', he⟩ := h d hd hdδ τ _ hτ hτ' hv'
  have hb := clean_total hbad halarm
  have hb' : ((K:ℝ)^2+1)*(4*(C*d^(8*(M:ℝ)))) ≤ C'*d^(8*(M:ℝ)) := by
    rw [← mul_assoc 4, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd.le _)
  have hb'' := hb.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg (box n).card)))
  exact (hs.compares (by positivity) (Real.sqrt_nonneg _) hroom hb'').thin hp hq
    (Critical.Cut.box_subset hr) (Real.rpow_nonneg hd.le _) ht (by linarith only [ht',hη])
    ((add_le_add hE le_rfl).trans he)

/-- The uniform ring estimate on the two moving chains. -/
def ThinWindow (l : Filter ℕ) (w : ℕ → ℝ) (m : ℕ) (p q : ℕ → ℤ → Letters A) : Prop :=
  ∃ κ ∈ Set.Ioc (0:ℝ) 1, ∃ y₀ > (0:ℝ), ∀ y v ε : ℝ, 0 < y → y ≤ y₀ → 0 < v → v ≤ y/10 → 0 < ε →
    ∀ M : ℕ, 1 ≤ M → ∀ B > (0:ℝ), ∀ a : ℕ, 4 ≤ a → ∃ C > (0:ℝ), ∀ L : ℝ,
      ∀ᶠ s in sample l w m L, near p q a C s →
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*(1-Real.log s.2) →
      ∀ τ : ℝ, 0 ≤ τ → τ+ε ≤ y/10 →
      let d := (Real.sqrt s.2)^κ
      let r := ⌊d^(-y)⌋₊
      let R := r + 4*⌊d^(-v)⌋₊
      let P := p s.1.1 (s.1.2.val+j)
      let Q := q s.1.1 (s.1.2.val+j)
      Thin P Q r R (ringEvent P Q r R (d^(τ+ε)/4)) (d^τ/2) (d^(5*(M:ℝ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
