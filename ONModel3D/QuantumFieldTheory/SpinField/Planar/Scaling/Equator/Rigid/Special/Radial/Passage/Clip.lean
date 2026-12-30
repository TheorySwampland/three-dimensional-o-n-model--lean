module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Orders
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Single insertions approximated by bounded local operators. Eighth order truncation errors absorb the third order growth of the current. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {X : H →L[ℂ] H} {a b s r q : ℝ}

/-- At heat s the insertion is approximated at norm cost at most 1/√s. -/
def Clips (A : ℝ → VonNeumannAlgebra H) (r : ℝ) (u v x y : H) : Prop :=
  ∃ D ≥ (0:ℝ), ∀ s > (0:ℝ), ∃ X ∈ A r, IsSelfAdjoint X ∧ s * ‖X‖ ≤ Real.sqrt s ∧
    ‖x - X u‖ ≤ s^4 * D ∧ ‖y - X v‖ ≤ s^4 * D

variable (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))

local notation "Φ" => g.heated hR hT

omit [CompleteSpace H] in
private theorem point_norm (u v : H) (k : Fin 3) (p : ℝ × ℂ) (s : ℝ) :
    ‖point g u v s k p‖ ≤ ‖g.op k s s‖ * ‖u‖ * ‖v‖ := by
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((g.op k s s).le_opNorm _) (norm_nonneg _)).trans_eq ?_
  rw [(R (-p)).norm_map,(R (-p)).norm_map]
  ring

omit [CompleteSpace H] in
private theorem perturb (ho : g.order = 3) (u v : H) (k : Fin 3) (D : ℝ) (hD : 0 ≤ D) :
    ∃ B ≥ (0:ℝ), ∀ s ∈ Ioc (0:ℝ) 1, ∀ x y x' y' : H, ‖x-x'‖ ≤ s^4 * D →
      ‖y-y'‖ ≤ s^4 * D → ∀ p,
        ‖turn g u v x y s k p - turn g u v x' y' s k p‖ ≤ B * s := by
  obtain ⟨K,hK,h⟩ := g.bound k
  refine ⟨K * (‖u‖ + ‖v‖) * D,by positivity,fun s hs x y x' y' hx hy p => ?_⟩
  have h₁ := h s hs
  rw [ho,Real.rpow_neg hs.1.le,Real.rpow_natCast] at h₁
  have he : turn g u v x y s k p - turn g u v x' y' s k p =
      point g u (y-y') s k p - point g (x-x') v s k p := by
    simp only [turn,point,map_sub,inner_sub_left,inner_sub_right]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (point_norm g _ _ _ _ _) (point_norm g _ _ _ _ _)).trans ?_)
  have hs' := hs.1
  calc
    _ ≤ K * (s^3)⁻¹ * ‖u‖ * (s^4 * D) + K * (s^3)⁻¹ * (s^4 * D) * ‖v‖ := by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)) hy (norm_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul h₁ hx (norm_nonneg _) (by positivity)) (norm_nonneg _))
    _ = _ := by field_simp

include hT in
theorem turn_control (hg : g.Local net) (ho : g.order = 3)
    (hO : Regions R net Ω A B)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hr : 0 < r) (hq : r ≤ q) (ha : 0 < a) (hb : 0 < b) (u v : H) {x y : H}
    (hc : Clips A r (heat a u) (heat b v) x y) :
    ∃ C : Fin 3 → ℝ, (∀ k, 0 ≤ C k) ∧ ∀ᶠ s in 𝓝[>] 0,
      Far C q (Real.sqrt s) (turn g (heat a u) (heat b v) x y s) := by
  let L := min 1 (min r (min a b))
  have hL : 0 < L := lt_min one_pos (lt_min hr (lt_min ha hb))
  have hL₁ : L ≤ 1 := min_le_left _ _
  have hLq : L ≤ q := (min_le_right _ _).trans ((min_le_left _ _).trans hq)
  have hL' : L ≤ min a b := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨D,hD,hc⟩ := hc
  choose F hF hf using fun k => turn_far g hT hg hsym k hL
  choose G hG hg' using fun k => perturb g ho (heat a u) (heat b v) k D hD
  refine ⟨fun k => G k + F k * ‖u‖ * ‖v‖,fun k =>
    add_nonneg (hG k) (mul_nonneg (mul_nonneg (hF k) (norm_nonneg _)) (norm_nonneg _)),?_⟩
  filter_upwards [Ioo_mem_nhdsGT hL] with s hs
  obtain ⟨X,hX,hsa,hcost,hx,hy⟩ := hc s hs.1
  have hs' := hs.2.le.trans hL₁
  intro k p hp ht
  obtain ⟨U,hU,hu,hM⟩ := hO.inner _ hr p _ hq hp ht X hX
  have h₁ := hf k p X hsa ⟨U,hU,fun z hz => hLq.trans (hu z hz),hM⟩
    a (hL'.trans (min_le_left _ _)) b (hL'.trans (min_le_right _ _)) s
    ⟨hs.1,hs.2.le⟩ u v
  have h₂ := hg' k s ⟨hs.1,hs'⟩ _ _ _ _ hx hy p
  rw [add_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add (h₂.trans ?_) (h₁.trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le
      (by rw [pow_two]; exact mul_le_of_le_one_right hs.1.le hs')) (hG k)
  · rw [show F k * s * ‖X‖ * ‖u‖ * ‖v‖ = F k * ‖u‖ * ‖v‖ * (s * ‖X‖) by ring]
    exact mul_le_mul_of_nonneg_left hcost
      (mul_nonneg (mul_nonneg (hF k) (norm_nonneg _)) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
