module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Conserve
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Causal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.Ring

/-! The two orders of a conserved field around one insertion between two heat vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {X : H →L[ℂ] H} {a b s r q : ℝ}

def point (g : Germ R heat (Fin 3)) (u v : H) (s : ℝ) (k : Fin 3) (p : ℝ × ℂ) : ℂ :=
  ⟪R (-p) u,g.op k s s (R (-p) v)⟫_ℂ

def turn (g : Germ R heat (Fin 3)) (u v x y : H) (s : ℝ) (k : Fin 3) (p : ℝ × ℂ) : ℂ :=
  point g u y s k p - point g x v s k p

variable (g : Germ R heat (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))

local notation "Φ" => g.heated hR hT

include hR

omit [CompleteSpace H] in
theorem point_continuous (u v : H) (s : ℝ) (k : Fin 3) : Continuous (point g u v s k) :=
  ((hR.strong u).comp continuous_neg).inner (𝕜 := ℂ)
    ((g.op k s s).continuous.comp ((hR.strong v).comp continuous_neg))

omit [CompleteSpace H] in
theorem turn_continuous (u v x y : H) (s : ℝ) (k : Fin 3) :
    Continuous (turn g u v x y s k) :=
  (point_continuous g hR u y s k).sub (point_continuous g hR x v s k)

include hT

theorem turn_smeared (u v x y : H) (s : ℝ) (h : Fin 3 → Test) :
    (∫ p, ∑ k, ((h k).toFun p : ℂ) * turn g u v x y s k p) =
      ⟪u,(Φ).op h s s y⟫_ℂ - ⟪x,(Φ).op h s s v⟫_ℂ := by
  have hi (z w : H) : Integrable fun p => ∑ k, ((h k).toFun p : ℂ) * point g z w s k p := by
    refine integrable_finsetSum _ fun k _ => ?_
    have hc := (h k).smooth.continuous
    simp only [← smul_eq_mul,Complex.coe_smul]
    exact (hc.smul (point_continuous g hR z w s k)).integrable_of_hasCompactSupport
      (h k).compact.smul_right
  have he (z w : H) : ⟪z,(Φ).op h s s w⟫_ℂ =
      ∫ p, ∑ k, ((h k).toFun p : ℂ) * point g z w s k p :=
    smeared_inner hR (fun k => g.op k s s) h z w
  rw [he,he,← integral_sub (hi u y) (hi x v)]
  simp only [turn,mul_sub,Finset.sum_sub_distrib]

theorem turn_gradient (hd : g.Conserved hR hT) (u v x y : H) (hs : 0 < s) (φ : Test) :
    (∫ p, ∑ k, ((gradient φ k).toFun p : ℂ) * turn g u v x y s k p) = 0 := by
  rw [turn_smeared g hR hT,hd φ s hs]
  simp

omit hR in
theorem turn_far (hg : g.Local net)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (k : Fin 3) {L : ℝ} (hL : 0 < L) :
    ∃ C ≥ (0:ℝ), ∀ (p : ℝ × ℂ) (X : H →L[ℂ] H), IsSelfAdjoint X →
      (∃ D : Set ℂ, IsOpen D ∧ (∀ y ∈ D, L ≤ ‖y‖) ∧ (R (-p)).conjStarAlgEquiv X ∈ net D) →
      ∀ a ≥ L, ∀ b ≥ L, ∀ s ∈ Ioc (0:ℝ) L, ∀ u v,
        ‖turn g (heat a u) (heat b v) (X (heat a u)) (X (heat b v)) s k p‖ ≤
          C * s * ‖X‖ * ‖u‖ * ‖v‖ := by
  obtain ⟨C,hC,h⟩ := hg k L hL
  refine ⟨C,hC,fun p X hX ⟨D,ho,hd,hm⟩ a ha b hb s hs u v => ?_⟩
  let Y := (R (-p)).conjStarAlgEquiv X
  have hY (w : H) : R (-p) (X w) = Y (R (-p) w) := by
    change _ = (R (-p)).conjStarAlgEquiv X _
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  have hsa : Y.adjoint = Y := by
    change star ((R (-p)).conjStarAlgEquiv X) = _
    rw [← map_star,hX.star_eq]
  let F := g.op k (a + s) s * Y * heat b - heat a * Y * g.op k s (s + b)
  have he : turn g (heat a u) (heat b v) (X (heat a u)) (X (heat b v)) s k p =
      ⟪R (-p) u,F (R (-p) v)⟫_ℂ := by
    have hl (w : H) : heat a (g.op k s s w) = g.op k (a+s) s w :=
      DFunLike.congr_fun (g.left k hs.1 hs.1 (hL.le.trans ha)) w
    have hr (w : H) : g.op k s s (heat b w) = g.op k s (s+b) w := by
      rw [add_comm s b]
      exact DFunLike.congr_fun (g.right k hs.1 hs.1 (hL.le.trans hb)) w
    simp only [turn,point,hY,← hT a (hL.le.trans ha),← hT b (hL.le.trans hb)]
    rw [← ContinuousLinearMap.adjoint_inner_right Y,hsa,hsym a (hL.trans_le ha),
      hsym a (hL.trans_le ha),hl,hr,← inner_sub_right]
    rfl
  have hn : ‖Y‖ = ‖X‖ := StarAlgEquiv.norm_map (R (-p)).conjStarAlgEquiv X
  have hb' : ‖F‖ ≤ C * s * ‖Y‖ := h D ho hd Y hm a ha b hb s hs
  rw [hn] at hb'
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (F.le_of_opNorm_le hb' _) (norm_nonneg _)).trans_eq ?_
  rw [(R (-p)).norm_map,(R (-p)).norm_map]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
