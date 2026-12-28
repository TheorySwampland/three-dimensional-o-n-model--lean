module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix.Comparison

/-! Sum the obligations at the first approaches. A terminal allowance
covers the part read before stopping, and any further charge is
evaluated under the stopped law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix

open MeasureTheory NonGaussian NonGaussian.Bridge Scaling.Thermal.Length.Weak
open scoped ENNReal Classical

variable {I E D α : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
  (T : Finset D) (P : D → I) (a : I) {q : I → ℝ} (B : Plan I)

theorem flow_const (r : I → ℝ) (y : I) (C : ℝ≥0∞) :
    Stop.flow G T P (fun _ => C) y r = C * Stop.flow G T P 1 y r := by
  have hm (_i : Unit) : Measurable (1 : (I → ℝ) → ℝ≥0∞) := measurable_const
  simpa only [Pi.one_apply,Finset.sum_singleton,mul_one] using
    Stop.flow_sum G T P r {()} (fun _ => C) (M := fun _ => 1) hm y

theorem visit_bounded (hq : 0 ≤ q) {Φ : List I → (I → ℝ) → ℝ≥0∞}
    (hΦ : ∀ u, Measurable (Φ u)) {C : ℝ≥0∞} (hc : C ≠ ⊤)
    (h : ∀ u r, 0 ≤ r → r ≤ q → Φ u r ≤ C) :
    visit G a q (B.before (due G T P Φ)) ≠ ⊤ := by
  refine visit_finite G T P B a hq (due_adapted G T P hΦ) hc ?_
  intro u y r hr he
  rw [← flow_const]
  exact Stop.flow_mono G T P hr (hΦ u) measurable_const (fun s hs ht => h u s hs (ht.trans he)) y

variable {Φ : List I → (I → ℝ) → ℝ≥0∞} {H D₀ : Process I} {F : (I → ℝ) → ℝ≥0∞}

theorem finite_comparison (hq : 0 ≤ q) (hd : adapted D₀)
    (hf : Measurable F) (hh : adapted H) (hΦ : ∀ u, Measurable (Φ u))
    {C M : ℝ≥0∞} (hc : C ≠ ⊤) (hm : M ≠ ⊤)
    (hu : ∀ u r, 0 ≤ r → r ≤ q → Φ u r ≤ C) (hv : ∀ r, 0 ≤ r → r ≤ q → F r ≤ M)
    (hD : ∀ u y r, 0 ≤ r → r ≤ q → B.test r ≤ B.limit →
      D₀ u y r + Stop.flow G T P (Φ u) y r ≤ Stop.flow G T P (Φ (u ++ [y])) y r)
    (h : ∀ u y r, 0 ≤ r → r ≤ q → B.test r ≤ B.limit →
      ∀ t ∈ Set.Ioo 0 (r y), let s := Function.update r y t
      Φ (u ++ [y]) s ≤ F s ∧ ∀ j,
        Stop.flow G T P (Φ (u ++ [y])) j s ≤ Stop.flow G T P F j s + H (u ++ [y]) j s) :
    visit G a q (B.before D₀) ≤ Stop.flow G T P F a q +
      ∫⁻ x : Point I, H x.word x.vertex x.table ∂law G a q B := by
  rw [law_apply G a q B hh]
  have hu' := visit_bounded G T P a B hq hΦ hc hu
  have hv' := visit_bounded G T P a B hq (Φ := fun _ => F) (fun _ => hf) hm (fun _ => hv)
  refine (transfer G a q hq (B.before_adapted hd) (exit_adapted G B hh)
    (B.before_adapted (due_adapted G T P hΦ))
    (B.before_adapted (payment_adapted G T P hf)) hu' hv'
    (transfer_step G T P B hf hh hΦ hD h)).trans (add_le_add ?_ le_rfl)
  rw [Plan.before]
  split
  · exact le_rfl
  exact zero_le

theorem exhaust (hq : 0 ≤ q)
    (hz : ∀ u y r, 0 ≤ r → r ≤ q → B.limit < B.test r → D₀ u y r = 0)
    {c : ℝ≥0∞}
    (h : ∀ n, visit G a q ({B with depth := n}.before D₀) ≤ c) :
    visit G a q D₀ ≤ c := by
  rw [visit,tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  let n := S.sup List.length + 1
  refine le_trans ?_ (h n)
  rw [visit,tsum_eq_iSup_sum]
  refine le_iSup_of_le S (Finset.sum_le_sum fun u hu => ?_)
  refine Finset.sum_le_sum fun y _ => arrival_mono G hq fun t ht he _ => ?_
  by_cases h₀ : B.test (t 0) ≤ B.limit
  · have hl : ({B with depth := n} : Plan I).live u (t 0) :=
      ⟨Nat.lt_succ_of_le (Finset.le_sup hu),h₀⟩
    exact (ite_eq_left hl).symm.le
  rw [hz u y _ ht he (lt_of_not_ge h₀)]
  exact zero_le

variable (Z : Finset α) (f : α → ℝ) (A : α → I → Prop) (Q : ℝ)
  {Y : α → I → (I → ℝ) → ℝ≥0∞} {g : α → (I → ℝ) → ℝ≥0∞}

def chosen (g : α → (I → ℝ) → ℝ≥0∞) (u : List I) :=
  Stop.value (Choose.picked Z f A Q u) f g

theorem draw (hq : 0 ≤ q) (b : I) (hY : ∀ z y, Measurable (Y z y))
    (hg : ∀ z, Measurable (g z)) (hf : Measurable F) (hh : adapted H)
    (hy : ∀ z ∈ Z, ∀ y r, 0 ≤ r → r ≤ q →
      Y z y r ≤ if B.test r ≤ B.limit then Stop.flow G T P (g z) y r else 0)
    {C M : ℝ≥0∞} (hc : C ≠ ⊤) (hm : M ≠ ⊤)
    (hu : ∀ u r, 0 ≤ r → r ≤ q → chosen Z f A Q g u r ≤ C)
    (hv : ∀ r, 0 ≤ r → r ≤ q → F r ≤ M)
    (h : ∀ u y r, 0 ≤ r → r ≤ q → B.test r ≤ B.limit →
      ∀ t ∈ Set.Ioo 0 (r y), let s := Function.update r y t
      chosen Z f A Q g (u ++ [y]) s ≤ F s ∧ ∀ j,
        Stop.flow G T P (chosen Z f A Q g (u ++ [y])) j s ≤
          Stop.flow G T P F j s + H (u ++ [y]) j s)
    {K : ℝ≥0∞}
    (hk : ∀ n, (∫⁻ x : Point I, H x.word x.vertex x.table ∂law G a q {B with depth := n}) ≤ K) :
    Choose.draw Z f A Q G q a b Y ≤ Stop.flow G T P F a q + K := by
  have hp (u : List I) : Measurable (chosen Z f A Q g u) := Stop.measurable_value _ _ hg
  have hd : adapted (Stop.due Z f A Q Y) := Stop.measurable_due Z f A Q hY
  refine (Stop.draw_le_tree Z f A Q G q a b hY).trans (exhaust G a B hq ?_ ?_)
  · intro u y r hr he hc'
    refine Finset.sum_eq_zero fun z hz => ?_
    have h' := hy z (Stop.born_sub Z f A Q u y hz) y r hr he
    rw [ite_eq_right hc'.not_ge] at h'
    rw [le_antisymm h' zero_le,mul_zero]
  intro n
  refine (finite_comparison G T P a {B with depth := n} hq hd hf hh hp hc hm hu hv
    ?_ h).trans (add_le_add le_rfl (hk n))
  intro u y r hr he hl
  unfold chosen
  rw [Stop.value_union,Stop.flow_add G T P r (Stop.measurable_value _ _ hg)
    (Stop.measurable_value _ _ hg),add_comm]
  refine add_le_add le_rfl ?_
  unfold Stop.due Stop.value
  rw [Stop.flow_sum G T P r _ _ hg]
  refine Finset.sum_le_sum fun z hz => mul_le_mul_right ?_ _
  exact (hy z (Stop.born_sub Z f A Q u y hz) y r hr he).trans_eq (ite_eq_left hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Prefix
end
