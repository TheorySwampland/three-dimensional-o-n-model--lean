module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Gram.Clip
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Weight

/-! A single width factor on a designated slot. The mixed-block and mean estimates
split according to whether the designated position is still present. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Table.Partition

variable {J : Type} [DecidableEq J] {w : J → ℝ} {A : Finset J}
    {e : J} {n θ : ℝ}

def marked (e : J) (θ : ℝ) (w : J → ℝ) (i : J) : ℝ :=
  w i * if i = e then θ else 1

theorem marked_nonneg (hθ : 0 ≤ θ) (hw : ∀ i, 0 ≤ w i) (e i : J) :
    0 ≤ marked e θ w i := mul_nonneg (hw i) (by split <;> first | exact hθ | norm_num)

theorem marked_prod :
    ∏ i ∈ A, marked e θ w i = (∏ i ∈ A, w i) * if e ∈ A then θ else 1 := by
  unfold marked
  rw [prod_mul_distrib,prod_ite_eq']

theorem marked_div :
    ∏ i ∈ A, marked e θ w i / n = (∏ i ∈ A, w i / n) * if e ∈ A then θ else 1 := by
  rw [prod_div_distrib,prod_div_distrib,marked_prod,mul_div_right_comm]

theorem marked_full [Fintype J] :
    ∏ i, marked e θ w i = (∏ i, w i)*θ := by rw [marked_prod,ite_eq_left (mem_univ _)]

theorem marked_const (w : ℝ) :
    ∏ i ∈ A, marked e θ (fun _ => w) i = w^#A * if e ∈ A then θ else 1 := by
  rw [marked_prod,prod_const]

theorem marked_price (r : ℕ) (g C : ℝ) (T : Finset J) :
    ∏ i ∈ A, marked e θ (price r g C T) i =
      g^#A*(r:ℝ)^(C*#(A ∩ T)) * if e ∈ A then θ else 1 := by
  rw [marked_prod,price_prod]

theorem marked_lower {r : ℕ} (hr : 1 ≤ r) {g : ℝ} (hg : 2 ≤ g)
    (C : ℝ) (T : Finset J) (hθ : 0 ≤ θ) :
    (r:ℝ)^(-(#A:ℝ)+C*#(A ∩ T)) * (if e ∈ A then θ else 1) ≤
      ∏ i ∈ A, marked e θ (price r g C T) i / (2*r) := by
  rw [marked_div]
  exact mul_le_mul_of_nonneg_right (price_lower hr hg C T A) (by split <;> first | exact hθ | norm_num)

theorem two_copies [Fintype J] {T : Finset J} :
    #(univ.filter fun a => twice id a ∈ T) = 2 * #T := by
  have he : univ.filter (fun a => twice id a ∈ T) = T.disjSum T := by
    ext a
    cases a <;> simp [twice]
  rw [he,card_disjSum,two_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
