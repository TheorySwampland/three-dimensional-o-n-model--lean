module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Inversion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The annular estimate after magnetic pushforward

In the chart annulus of radii two and four the preimages stay at least
one fifth of the unit separation from the fixed insertions. Pairwise
separations decrease by at most a factor of twenty-five.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

namespace Motion

variable {p x y : Space} {δ c s : ℝ} {m : ℕ}

theorem range (hp : ‖p‖ = 1) (hx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4) :
    x ≠ -p ∧ 1 ≤ ‖x+p‖ ∧ ‖x+p‖ ≤ 5 := by
  have hl := norm_le_norm_sub_add x (-p)
  rw [sub_neg_eq_add,norm_neg,hp] at hl
  refine ⟨fun he => ?_,by linarith [hx.1],by linarith [norm_add_le x p,hx.2]⟩
  rw [he,norm_neg,hp] at hx
  exact (by linarith [hx.1])

theorem packed (hp : ‖p‖ = 1) (hx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4) :
    1/5 ≤ ‖fromChart p x‖ ∧ ‖fromChart p x‖ ≤ 4 ∧ 1/5 ≤ dist (fromChart p x) p := by
  obtain ⟨hne,hl,hu⟩ := range hp hx
  have hpos := zero_lt_one.trans_le hl
  rw [distance_first hp hne,distance_second]
  refine ⟨(le_div_iff₀ hpos).mpr ?_,(div_le_iff₀ hpos).mpr ?_,?_⟩
  · linarith [hx.1]
  · linarith [hx.2]
  rw [← one_div]
  exact one_div_le_one_div_of_le hpos hu

theorem separated (hp : ‖p‖ = 1) (hx : 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 4) (hy : 2 ≤ ‖y‖ ∧ ‖y‖ ≤ 4)
    (h : c*s ≤ dist x y) : (c/25)*s ≤ dist (fromChart p x) (fromChart p y) := by
  obtain ⟨hne,h₁,h₂⟩ := range hp hx
  obtain ⟨hne',h₃,h₄⟩ := range hp hy
  rw [distance hne hne',div_mul_eq_mul_div]
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 25)).trans ?_
  refine div_le_div_of_nonneg_left dist_nonneg (mul_pos (zero_lt_one.trans_le h₁)
    (zero_lt_one.trans_le h₃)) ?_
  exact (mul_le_mul h₂ h₄ (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)

def weights (p : Space) (δ : ℝ) (z : Fin m → Space) : ℝ :=
  ∏ i, ‖z i+p‖ ^ (-2*δ)

def pull (p : Space) (δ : ℝ) (F : (Fin m → Space) → ℝ) (z : Fin m → Space) : ℝ :=
  weights p δ z * F (fromChart p ∘ z)

theorem weights_nonneg (p : Space) (δ : ℝ) (z : Fin m → Space) : 0 ≤ weights p δ z :=
  Finset.prod_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _

theorem weights_pos {z : Fin m → Space} (hz : ∀ i, z i ≠ -p) (δ : ℝ) :
    0 < weights p δ z :=
  Finset.prod_pos fun i _ => Real.rpow_pos_of_pos
    (norm_pos_iff.mpr fun h => hz i (eq_neg_of_add_eq_zero_left h)) _

/-- Separation in the original coordinates of the two fixed points. -/
def Packed (p : Space) (δ : ℝ) (F : (Fin m → Space) → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
    ∀ y : Fin m → Space,
      (∀ i, 1/5 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 4 ∧ 1/5 ≤ dist (y i) p) →
      (∀ i j, i ≠ j → c*s ≤ dist (y i) (y j)) → |F y| ≤ C * (s^(-δ))^m

theorem Packed.annulus {F : (Fin m → Space) → ℝ} (h : Packed p δ F)
    (hp : ‖p‖ = 1) (hd : 0 ≤ δ) (hc : 0 < c) :
    ∃ C : ℝ, ∀ s : ℝ, 0 < s → s ≤ 1 →
      ∀ y : Fin m → Space, (∀ i, 1+1 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 1+3) →
      (∀ i j, i ≠ j → c*s ≤ dist (y i) (y j)) →
      |pull p δ F y| ≤ C * (s^(-δ))^m := by
  obtain ⟨C,hC⟩ := h (c/25) (by positivity)
  refine ⟨C,fun s hs hs' y hy hy' => ?_⟩
  have hy₀ (i : Fin m) : 2 ≤ ‖y i‖ ∧ ‖y i‖ ≤ 4 := by
    constructor <;> linarith [(hy i).1,(hy i).2]
  have hw : weights p δ y ≤ 1 := Finset.prod_le_one₀
    (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
    (fun i _ => Real.rpow_le_one_of_one_le_of_nonpos (range hp (hy₀ i)).2.1 (by linarith))
  rw [pull,abs_mul,abs_of_nonneg (weights_nonneg _ _ _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans
    (hC s hs hs' _ (fun i => packed hp (hy₀ i))
      (fun i j hij => separated hp (hy₀ i) (hy₀ j) (hy' i j hij)))

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
