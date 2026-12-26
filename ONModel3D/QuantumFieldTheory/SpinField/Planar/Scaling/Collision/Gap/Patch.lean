module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Patch.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap.Sphere

/-! One relative patch width works at every near radius. After
rescaling, the displacement of the patch costs at most twice this
width and the sampling neighborhood costs one further width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap

open QFTInfra.Foundation
open Collision.Ring (factor factor_pos)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {b : ℕ → ℝ}

theorem patch_estimate (h : Input ν S z μ Δ) (hb : CollisionLaw μ Δ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1/8 ∧ ∀ {y v w : Point 2} {u : ℝ}, Setting y v u α →
      w ∈ (patch Δ v u α).region →
      Cloud.Estimate ν z [0,0] [v,w] (b 2 * powerKernel Δ 0 v ^ 2)
        (ε * factor Δ u ^ 2) ∧
      |powerKernel Δ 0 w - powerKernel Δ 0 v| ≤ ε * factor Δ u := by
  obtain ⟨δ,hδ,hfour⟩ := sphere h hb hε
  obtain ⟨ρ,hρ,hpair⟩ := sphere_pair Δ hε
  let α := min (1/8) (min (δ/4) (ρ/4))
  have hα : 0 < α := by unfold α; positivity
  have h₁ : α ≤ δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : α ≤ ρ/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨α,hα,min_le_left _ _,?_⟩
  intro y v w u hs hw
  have hd := hs.patch_scale hw
  constructor
  · refine ⟨α*u,hs.mul_pos,?_⟩
    intro P N hi hp hn
    have hP : P.length = 2 := hp.length_eq
    have hN : N.length = 2 := hn.length_eq
    rw [quad_scale h hs.pos hi hP hN,power_scale Δ hs.pos v,mul_pow,
      mul_left_comm (b 2),← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm ε]
    refine mul_le_mul_of_nonneg_left (hfour _ hs.unit_scale _ _
      (by rw [List.length_map,hP]) (by rw [List.length_map,hN]) ?_ ?_ ?_) (sq_nonneg _)
    · rw [← List.map_append]
      exact hi.map (smul_right_injective _ (inv_ne_zero hs.pos.ne'))
    · intro p hmem
      obtain ⟨x,hx,he⟩ := near_scale hs.pos hp hmem
      have hx' : x = 0 := by simpa using hx
      rw [hx',smul_zero,dist_zero_right] at he
      linarith only [he,h₁,hδ]
    · intro q hmem
      obtain ⟨x,hx,he⟩ := near_scale hs.pos hn hmem
      have hx' : x = v ∨ x = w := by simpa using hx
      rcases hx' with rfl | rfl
      · linarith only [he,h₁,hδ]
      · exact (dist_triangle _ _ _).trans_lt
          ((add_lt_add_of_lt_of_le he hd).trans_le (by linarith only [h₁,hδ]))
  · rw [power_scale Δ hs.pos w,power_scale Δ hs.pos v,← mul_sub,
      abs_mul,abs_of_pos (factor_pos Δ hs.pos),mul_comm ε]
    exact mul_le_mul_of_nonneg_left
      (hpair _ _ hs.unit_scale (by linarith only [hd,h₂,hρ])) (factor_pos Δ hs.pos).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Gap
