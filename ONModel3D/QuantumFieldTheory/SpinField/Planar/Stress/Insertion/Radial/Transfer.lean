module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Forms

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Geometry
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! Scaling a translated test gives the translation and special-conformal
operators opposite weights. The identities are valid after testing by
any finite radial word. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t : ℝ}

variable {n : ℕ} {y : Config 2 n}

theorem orbit_state (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t)
    (x : Word) (l : Fin n → Fin 2) (hy : Good y) :
    ⟪orbit G Δ t x, state G Δ l y⟫_ℝ =
      energy Δ n t * ⟪vector G Δ x, state G Δ l (t • y)⟫_ℝ := by
  have he := orbit_inner hc x (hy.word l) ht.1 ht.2 one_pos le_rfl
  rw [orbit_one,mul_one,vector_eq_state G Δ (hy.word l)] at he
  rw [← real_inner_smul_right]
  exact he

theorem orbit_P (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t)
    (x : Word) (l : Fin n → Fin 2) (hy : Good y) (i : Fin 3) :
    ⟪orbit G Δ t x, P G Δ l y i⟫_ℝ =
      energy Δ n t * (t * ⟪vector G Δ x, P G Δ l (t • y) i⟫_ℝ) := by
  have h₁ := (hasDerivAt_const (0:ℝ) (orbit G Δ t x)).inner ℝ (step_state hc l hy i)
  have hd := through (state_deriv hc l (hy.shrink ht.1 ht.2)).differentiableAt
    (t • translation n i)
  rw [map_smul] at hd
  have h₂ := ((hasDerivAt_const (0:ℝ) (vector G Δ x)).inner ℝ hd).const_mul (energy Δ n t)

  rw [inner_zero_left, add_zero] at h₁ h₂
  rw [real_inner_smul_right] at h₂
  have hs : Tendsto (step y i) (𝓝 0) (𝓝 y) := by
    simpa using (step_deriv y i).continuousAt.tendsto
  refine h₁.unique (h₂.congr_of_eventuallyEq ?_)
  filter_upwards [hs.eventually hy.eventually] with u hu
  rw [orbit_state hc ht x l hu, step, smul_add, smul_comm t u]

private theorem move_P_word (hc : G.IsConformal (fun _ => Δ))
    (ht : UnitRadius t) (hs : UnitRadius s) (i : Fin 3) (x y : Word) :
    ⟪orbit G Δ t x, energy Δ y.length s • Word.P G Δ i (hs.word y)⟫_ℝ =
      t * ⟪vector G Δ x, energy Δ y.length (t*s) •
        Word.P G Δ i ((ht.mul hs).word y)⟫_ℝ := by
  change ⟪orbit G Δ t x, energy Δ y.length s • P G Δ y.label (s • y.point) i⟫_ℝ =
    t * ⟪vector G Δ x, energy Δ y.length (t*s) • P G Δ y.label ((t*s) • y.point) i⟫_ℝ
  rw [real_inner_smul_right, real_inner_smul_right, orbit_P hc ht x _ (y.good.shrink hs.1 hs.2),
    energy_mul Δ _ ht.1 hs.1, smul_smul]
  ring

private theorem P₀_shrink (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ)
    (ht : UnitRadius t) (i : Fin 3) :
    (P₀ G Δ i).comp (shrink Δ ht) =
      lin (fun x => energy Δ x.length t • Word.P G Δ i (ht.word x)) := by

  apply lin_eq
  intro x
  rw [LinearMap.comp_apply, shrink_raw, map_smul,P₀,lin_raw,lin_raw]

theorem move_P (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t)
    (hs : UnitRadius s) (i : Fin 3) (p q : Raw) :
    ⟪S G Δ t p, P₀ G Δ i (shrink Δ hs q)⟫_ℝ =
      t * ⟪lift G Δ p, P₀ G Δ i (shrink Δ (ht.mul hs) q)⟫_ℝ := by
  change ⟪S G Δ t p, (P₀ G Δ i).comp (shrink Δ hs) q⟫_ℝ =
    t * ⟪lift G Δ p, (P₀ G Δ i).comp (shrink Δ (ht.mul hs)) q⟫_ℝ
  rw [P₀_shrink, P₀_shrink,S,← lin_vector,lin_combine,lin_combine,lin_combine,lin_combine,
    inner_combine,inner_combine]
  simp only [move_P_word hc ht hs, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem shrink_congr (Δ : ℝ) (ht : UnitRadius t) (hs : UnitRadius s) (he : t = s) :
    shrink Δ ht = shrink Δ hs := by subst s; rfl

theorem move_K (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t)
    (hs : UnitRadius s) (i : Fin 3) (p q : Raw) :
    ⟪S G Δ t p, K₀ G Δ i (shrink Δ hs q)⟫_ℝ =
      s * ⟪lift G Δ q, P₀ G Δ i (shrink Δ (ht.mul hs) p)⟫_ℝ := by
  rw [← lift_shrink G Δ ht, ← adjoint₀ hc, lift_shrink,
    real_inner_comm,move_P hc hs ht,shrink_congr Δ (hs.mul ht) (ht.mul hs) (mul_comm s t)]

theorem move_K_one (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t)
    (i : Fin 3) (p q : Raw) :
    ⟪lift G Δ p, K₀ G Δ i (shrink Δ ht q)⟫_ℝ =
      t * ⟪lift G Δ q, P₀ G Δ i (shrink Δ ht p)⟫_ℝ := by
  have he := move_K hc unit_one ht i p q
  rw [S_one,shrink_congr Δ (unit_one.mul ht) ht (one_mul t)] at he
  exact he

theorem move_X (hc : G.IsConformal (fun _ => Δ)) (ht : UnitRadius t)
    (hs : UnitRadius s) (i : Fin 3) (p q : Raw) :
    ⟪lift G Δ (shrink Δ ht p), X₀ G Δ i (shrink Δ hs q)⟫_ℝ =
      t * ⟪lift G Δ p, P₀ G Δ i (shrink Δ (ht.mul hs) q)⟫_ℝ +

      s * ⟪lift G Δ q, P₀ G Δ i (shrink Δ (ht.mul hs) p)⟫_ℝ := by
  rw [lift_shrink, X₀_apply, inner_add_right, move_P hc ht hs, move_K hc ht hs]

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
