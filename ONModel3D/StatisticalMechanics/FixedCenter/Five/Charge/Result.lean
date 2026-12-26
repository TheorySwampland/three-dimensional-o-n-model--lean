module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Joint
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Budget

/-! The fixed-data endpoint charges for the ordered heat estimate and the
ordinary slope moments, centerstep/heat.md (3) and centerstep/rate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open MeasureTheory
open Split (Box avg plus minus law)
open Angular (Sp Sq)

/-- Marginal charges valid simultaneously for every ordered pair and every
velocity in the coordinate box. -/
theorem charge (D ℓ : ℝ) (hl : 1 < ℓ) (hu : ℓ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {u v : E → V} {J : E → ℝ}, Network u v J D → ∀ (t : E → ℝ) {d : V → ℝ}, Box d →
      ∀ {r h k : ℝ} {K : ℕ}, 0 < r → r ≤ 1 → 0 ≤ h → h ≤ 1 → 1 ≤ k → D^2/2 ≤ K →
      ∃ a b, Heat.SlopeBound d (Sp u v J t d) (Sq u v J t d) (2*h) (C*k) a b ∧
          avg d (plus u v J t d) a + avg d (minus u v J t d) b ≤
            C * (1+(K:ℝ))^6 * budget u v J t d ℓ r k K := by
  obtain ⟨C,hC⟩ := exists_bound D ℓ
  refine ⟨8*C,mul_pos (by norm_num) hC.pos,?_⟩
  intro V E _ _ _ u v J hJ t d hd r h k K hr hr' _ hh hk hK
  let G : Frame V E := ⟨u,v,J,t,d,D,C,ℓ,r,K,hJ,hd,hC,hl,hu,hr,hr',hK⟩
  exact ⟨G.endpoint k, fun y => G.endpoint k (d-y), G.slopeBound hk hh, G.joint_mean hk⟩

/-- Both ordinary layers on an arbitrary ordered coupling. -/
theorem ordinary (D ℓ : ℝ) (hl : 1 < ℓ) (hu : ℓ < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
      {u v : E → V} {J : E → ℝ}, Network u v J D → ∀ (t : E → ℝ) {d : V → ℝ}, Box d →
      ∀ {r : ℝ} {K : ℕ}, 0 < r → r ≤ 1 → D^2/2 ≤ K →
      ∀ {π}, Transport.IsPlan (law d (plus u v J t d)) (law d (minus u v J t d)) π →
      (∀ᵐ z ∂π, z.2 ≤ z.1) →
      (∫ z, comparison u v J d ℓ z ∂π) ≤ C * (1+(K:ℝ))^6 * budget u v J t d ℓ r 1 K := by
  obtain ⟨C,hC⟩ := exists_bound D ℓ
  refine ⟨8*C,mul_pos (by norm_num) hC.pos,?_⟩
  intro V E _ _ _ u v J hJ t d hd r K hr hr' hK π hπ ho
  let G : Frame V E := ⟨u,v,J,t,d,D,C,ℓ,r,K,hJ,hd,hC,hl,hu,hr,hr',hK⟩
  exact G.ordinary_mean hπ ho

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
