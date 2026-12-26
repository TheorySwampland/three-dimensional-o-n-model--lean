module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Two widely separated translates of a square-summable function
have small overlap on every finite set. A single finite core controls
the square tails of both translates, independently of their centers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

variable {f : Site → ℝ} {ε : ℝ}

private theorem outside (hn : ∀ x, 0 ≤ f x) (hs : Summable (fun x => f x ^ 2)) (he : 0 < ε) :
    ∃ T : Finset Site, ∀ a b : Site, ∀ Λ : Finset Site, (∀ x ∈ Λ, x-a ∉ T) →
      ∑ x ∈ Λ, f (x-a) * f (x-b) ≤ ε := by
  let M := (∑' x, f x ^ 2) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (tsum_nonneg fun x => sq_nonneg (f x)) zero_lt_one
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp hs _ (div_pos (sq_pos_of_pos he) hM)
  refine ⟨T,fun a b Λ hΛ => ?_⟩
  have hinj (y : Site) : Function.Injective (fun x : Site => x-y) := sub_left_injective
  have ha : (∑ x ∈ Λ, f (x-a)^2) ≤ ε^2 / M := by
    have hd : Disjoint (Λ.image fun x => x-a) T := by
      refine Finset.disjoint_left.mpr fun y hy => ?_
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact hΛ x hx
    have h := hT _ hd
    rw [Finset.sum_image (hinj a).injOn,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h.le
  have hb : (∑ x ∈ Λ, f (x-b)^2) ≤ M := by
    have h := hs.sum_le_tsum (Λ.image fun x => x-b) (fun x _ => sq_nonneg _)
    rw [Finset.sum_image (hinj b).injOn] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (hn _) (hn _)) he.le).mp ?_
  refine (Finset.sum_mul_sq_le_sq_mul_sq Λ (fun x => f (x-a)) (fun x => f (x-b))).trans ?_
  exact (mul_le_mul_of_nonneg_left hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
    ((le_div_iff₀ hM).mp ha)

theorem translate (hn : ∀ x, 0 ≤ f x) (hs : Summable (fun x => f x ^ 2))
    {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ a b : Site, L ≤ ‖a-b‖ → ∀ Λ : Finset Site,
      ∑ x ∈ Λ, f (x-a) * f (x-b) ≤ ε := by
  obtain ⟨T,hT⟩ := outside hn hs (half_pos he)
  let R := ∑ x ∈ T, ‖x‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmem (x : Site) (hx : x ∈ T) : ‖x‖ ≤ R :=
    Finset.single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hx
  refine ⟨R+R+1,by positivity,fun a b hab Λ => ?_⟩
  have hout (x : Site) (ha : x-a ∈ T) : x-b ∉ T := by
    intro hb
    have hdist : ‖a-b‖ ≤ R+R := by
      rw [show a-b = (x-b) - (x-a) by abel]
      exact (norm_sub_le _ _).trans (add_le_add (hmem _ hb) (hmem _ ha))
    linarith only [hab,hdist]
  rw [← Finset.sum_filter_add_sum_filter_not Λ (fun x => x-a ∈ T)]
  refine (add_le_add ?_ (hT a b _ (fun _ hx => (Finset.mem_filter.mp hx).2))).trans_eq
    (add_halves ε)
  simp_rw [mul_comm (f (_-a))]
  exact hT b a _ (fun x hx => hout x (Finset.mem_filter.mp hx).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
