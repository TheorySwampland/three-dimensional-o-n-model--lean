module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Boundary
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare.Entropy

/-! The fixed-radius optimal split satisfies the requirements for the
passage to all observations. The same degree-dependent constant controls
each term, including the entropy along the interpolating segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare

open MeasureTheory
open Split (Box law plus minus)
open Transport (IsOptimal cost)

theorem Input.ready {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (A : Input V E) :
    Passage.Ready A.u A.v A.J A.s₀ A.d A.D A.t A.b A.h A.amount A.π :=
  ⟨A.net, A.box, A.pos, A.small, A.lower, A.upper, A.cut, A.width, A.floor,
    A.opt, A.order, A.regular, A.trial_le, A.count_le, A.edge_le, A.entropy, A.curve, A.thermal⟩

theorem ready (D : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {u v : E → V} {J : E → ℝ}, Network u v J D → ∀ {d : V → ℝ}, Box d →
      ∀ {t : ℝ} {s₀ : E → ℝ}, 0 < t → t ≤ 1/2 → (∀ e, |s₀ e| ≤ t) →
      ∀ {b h k : ℝ} {K : ℕ}, t ≤ b → b ≤ 1 → 0 < h → h ≤ b → 1 ≤ k → k*h^2 ≤ 1 →
      b^2 ≤ k^(1-(1.9999:ℝ)) → h^(1.9999:ℝ) ≤ k^(1-(1.9999:ℝ)) → D^2/2 ≤ K →
      ∀ {π}, IsOptimal (law d (plus u v J s₀ d)) (law d (minus u v J s₀ d))
        (cost (Heat.truncated h)) π →
      ∀ {X : ℝ}, 0 ≤ X → (∫ z, cost (Heat.truncated h) z ∂π) ≤ h^2 * X →
      Passage.Ready u v J s₀ d D t b h
        (C * (1+(K:ℝ))^6 * (X + Charge.budget u v J s₀ d 1.9999 (√t) k K +
          √t * Fintype.card V)) π := by
  refine ⟨coefficient D, coefficient_pos D, ?_⟩
  intro V E _ _ _ u v J hn d hd t s₀ ht ht' hs b h k K hb hb' hh hw hk hkh hf hr hK π hop X hX hc
  let A : Input V E := ⟨u, v, J, s₀, d, D, t, b, h, k, K, X, π, hn, hd, ht, ht', hs, hb, hb', hh,
    hw, hk, hkh, hf, hr, hK, hop, hX, hc⟩
  rw [mul_assoc (coefficient D)]
  exact A.ready

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Prepare
end
