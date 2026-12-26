module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Setup

/-! The suborder estimate for all choices of the deleted slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

namespace Setup

variable {E : Setup 𝒯 g m v}

variable {z ρ δ : ℝ} {t : ℤ} {I : Mark R}

theorem width_price (hz : 0 < z) (hz' : z ≤ 4*I.size) (hδ : δ ≤ 1/50) :
    z^(1/50:ℝ) ≤ 4 * I.size^δ := by
  have h := Real.rpow_le_rpow hz.le hz' (by norm_num : (0:ℝ) ≤ 1/50)
  rw [Real.mul_rpow (by norm_num) I.size_pos.le] at h
  exact h.trans (mul_le_mul ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4)
    (by norm_num : (1:ℝ)/50 ≤ 1)).trans_eq (Real.rpow_one _))
    (Real.rpow_le_rpow_of_exponent_ge I.size_pos I.size_le hδ)
    (Real.rpow_nonneg I.size_pos.le _) (by norm_num))

theorem deletion_price [NeZero d] (hv : 0 < v) (S : Pick d u)
    (hz : 0 < z) (hz' : z ≤ 4*I.size) (hδ : δ ≤ 1/50)
    (hρ : 8 * Cap.normalize (d+u) v * Cap.Trial.baseSize (d+u) ≤ ρ) :
    2 * Cap.normalize (d+u) v * (Cap.Trial.baseSize (d+u) *
        Cap.factor (Pick.origin d u) (z^(1/50:ℝ)) S.valᶜ) ≤
      if removed S then ρ else ρ * I.size^δ := by
  have hn : 0 ≤ Cap.normalize (d+u) v := by unfold Cap.normalize; positivity
  have hb := Cap.Trial.baseSize_nonneg (d+u)
  simp only [removed,Cap.factor,decide_eq_true_eq,mem_compl]
  by_cases h : Pick.origin d u ∈ S.val
  · rw [ite_eq_right (not_not.mpr h),ite_eq_left h,mul_one]
    exact (mul_le_mul_of_nonneg_right (by linarith) hb).trans hρ
  · rw [ite_eq_left h,ite_eq_right h]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hρ (Real.rpow_nonneg I.size_pos.le _))
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (width_price hz hz' hδ) hb) (by positivity)).trans_eq (by ring)

theorem Passed.suborder {b : ι} {k : Fin K} {ξ : Record K}
    (h : E.Passed b k ξ r p t z) (hr : 4 ≤ r) (hr' : r ≤ J)
    (hπ : 1/2 ≤ P.cond (signal i j _) ν.toMeasure k (g K) ξ)
    (hz : 0 < z) (hz' : z ≤ 4*I.size) (hδ : δ ≤ 1/50)
    (hi : Within (I.label s w) t z R)
    (hρ : 8 * Cap.normalize r v * Cap.Trial.baseSize r ≤ ρ)
    {χ : Cell J K ↥(slab s w R) → ℝ} {q : ℕ}
    (hc : χ = E.board.restrict I (family _ A R p r) q)
    (hf : √(norm (7/2) (Schatten.lift Report.final χ Report.table k (E.board.G k ξ))) ≤
      ρ * I.size^δ) :
    Suborder P.site m v k (I.label s w) χ r (E.board.G k ξ) ρ (I.size^δ) := by
  refine ⟨hr,hr',fun a ha => ?_,hf,?_⟩
  · rw [hc,Board.restrict] at ha
    exact (ite_ne_right_iff.mp ha).1.1.1
  intro d _ _ u hu S
  subst r
  refine ⟨fun y => subweight A L R v p (Pick.origin d u) (band _ t z R) S.valᶜ (retain S y),
    ?_,?_⟩
  · rw [hc]
    exact subweight_pick (P := E.board) rfl (fun _ => rfl) E.small E.thin hi q k S hr' p
  refine (minor_norm E.keep E.reg E.board.tame b k.isLt.le hπ (band _ t z R) S
    (Pick.origin d u) p E.positive).trans ?_
  have hn : 0 ≤ Cap.normalize (d+u) v := by unfold Cap.normalize; have := E.positive; positivity
  exact (mul_le_mul_of_nonneg_left (h (Pick.origin d u) S.valᶜ) (by positivity)).trans
    (deletion_price E.positive S hz hz' hδ hρ)

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
