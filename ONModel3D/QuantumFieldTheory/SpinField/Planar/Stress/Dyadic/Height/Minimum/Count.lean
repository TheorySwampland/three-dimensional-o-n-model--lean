module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Chain

/-! # Uniform cost of a bounded group of cells

The number of private heights is bounded in the coordinates of the
height layer. It need not pay the number of reporting cells contained
in the selected region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

open QFTInfra.Foundation StatisticalMechanics
open Root (embed nearest)

theorem indices_nonempty {V : Finset (Point 2)} (h : V.Nonempty) : (indices V).Nonempty := by
  obtain ⟨x,hx⟩ := h
  exact ⟨nearest x,Finset.mem_biUnion.mpr ⟨x,hx,nearest_active x⟩⟩

theorem indices_subset {V : Finset (Point 2)} {z : Point 2} {R : ℕ}
    (h : ∀ x ∈ V, ‖x-z‖ ≤ (R : ℝ)) :
    indices V ⊆ (box (R+5)).image (nearest z + ·) := by
  intro j hj
  obtain ⟨x,hx,hjx⟩ := Finset.mem_biUnion.mp hj
  refine Finset.mem_image.mpr ⟨j - nearest z,Critical.mem_box_norm.mpr ?_, by abel⟩
  have h₁ := dist_triangle (embed j) x z
  have h₂ := dist_triangle (embed j) z (embed (nearest z))
  rw [dist_comm (embed j) x] at h₁
  simp only [dist_eq_norm] at h₁ h₂
  have h₃ : ‖z - embed (nearest z)‖ ≤ 1 / 2 := phase_bound z
  rw [← embed_norm,map_sub,Nat.cast_add,Nat.cast_ofNat]
  linarith [active_lt hjx,h x hx]

theorem small_indices {V : Finset (Point 2)} {z : Point 2} {R : ℕ}
    (h : ∀ x ∈ V, ‖x-z‖ ≤ (R : ℝ)) : (indices V).card ≤ (box (R+5)).card :=
  (Finset.card_le_card (indices_subset h)).trans Finset.card_image_le

def price (R : ℕ) : ℝ≥0∞ := (box (R+5)).card * ENNReal.ofReal amplitude⁻¹

theorem price_ne_top (R : ℕ) : price R ≠ ⊤ := by
  unfold price
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top

theorem cost_indices {V : Finset (Point 2)} {z : Point 2} {R : ℕ}
    (h : ∀ x ∈ V, ‖x-z‖ ≤ (R : ℝ)) : cost (indices V) ≤ price R :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast small_indices h) bot_le

theorem cost_list {R : ℕ} {L : List (Finset (Point 2))}
    (h : ∀ V ∈ L, ∃ z, ∀ x ∈ V, ‖x-z‖ ≤ (R : ℝ)) :
    ((L.map indices).map cost).prod ≤ price R ^ L.length := by
  induction L with
  | nil => simp
  | cons V L ih =>
    obtain ⟨z,hz⟩ := h V List.mem_cons_self
    rw [List.map_cons,List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul (cost_indices hz) (ih (fun T hT => h T (List.mem_cons_of_mem _ hT)))
      bot_le bot_le

theorem estimate_bounded {I : Type} (X : I → Point 2) {R : ℕ}
    {L : List (Finset (Point 2))} (hL : ∀ V ∈ L, V.Nonempty)
    (hR : ∀ V ∈ L, ∃ z, ∀ x ∈ V, ‖x-z‖ ≤ (R : ℝ))
    {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) {B : ℝ≥0∞}
    (hb : DoseBound B (L.map indices) (fun a => F (fun i => observe a (X i)))) :
    (∫⁻ b, F (fun i => value b (X i)) ∂uniform) ≤ price R ^ L.length * B := by
  refine (estimate X ?_ hf hb).trans (mul_le_mul_of_nonneg_right (cost_list hR) bot_le)
  intro S hS
  obtain ⟨V,hV,rfl⟩ := List.mem_map.mp hS
  exact indices_nonempty (hL V hV)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
