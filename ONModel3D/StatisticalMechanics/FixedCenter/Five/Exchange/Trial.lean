module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange.Cost

/-! Use the first tilt as a reference and charge replacements with a Bernoulli test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange

open Filter MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange mean_add mean_sub mean_const_mul mean_neg mean_const mean_mono continuous_exchange)
open Large.Plane
open Moderate.Exchange
open Closure (q p slack power)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {H ρ F G : (V → Spin N) → ℝ} {u v : E → V} {J s : E → ℝ}
  {c D ε Λ : ℝ}

variable {P : Family N (Fin 5)}

variable [DecidableEq V] {l : ℕ} {t : ℝ}

def Cost.replacement (A : Cost N D) (u v : E → V) (J s : E → ℝ) (l : ℕ) (t : ℝ) (w : V → ℝ) :=
  price u v J q 0 (A.loss t) (floorRadius N) (fun e => 2^l * s e) w

def tilt (u v : E → V) (J s : E → ℝ) (P : Family N (Fin 5)) : (V → Spin N) → ℝ :=
  localRatio (P.first 0) (P.second 0) u v J 0 s

theorem trial_pos (hF : Continuous F) (hp : ∀ σ, 0 < F σ) (ht : 0 < t) (ht₁ : t < 1)
    (D : ℝ) (σ : V → Spin N) : 0 < trial D t F σ := by
  have h := le_trial (D := D) ht.le ht₁.le hF (fun σ => (hp σ).le) ∅ σ (hp σ).le fun y _ => by
    have he : LayerBridge.Capacity.splice ∅ σ y = σ :=
      funext fun i => by simp [LayerBridge.Capacity.splice]
    rw [he]
  rw [card_empty,pow_zero,one_mul] at h
  exact (mul_pos (pow_pos (sub_pos.mpr ht₁) _) (hp σ)).trans_le h

variable (A : Cost N D) (h : Network u v J D)
include h

theorem upper (ht : 0 < t) (ht₁ : t < 1) (hP : ∀ σ, 0 < ρ σ) (hr : Continuous ρ)
    (hF : Continuous F) (hG : Continuous G) (hp : ∀ σ, 0 < G σ) (hc : 1 ≤ c)
    (hg : ∀ σ, c * Real.log (ρ σ) + F σ ≤ Real.log (trial D t G σ)) :
    c * Real.log (mean (exchange u v J) ρ) + expect (exchange u v J) ρ F ≤
      Real.log (mean (exchange u v J) G) := by
  have hH := continuous_exchange u v J N
  have hl := continuous_trial hG D t
  have h₀ := trial_pos hG hp ht ht₁ D
  exact (compare hH hr hP hF hl h₀ hc hg).trans (Real.log_le_log (pos hH hl h₀)
    (mean_trial_le h.strength h.degree ht.le ht₁.le hG fun σ => (hp σ).le))

theorem Cost.control (ht : 0 < t) (ht₁ : t < 1) (P : Family N (Fin 5)) (s : E → ℝ) (l : ℕ) :
    p * 4^l * Large.gain u v J (P.first 0) (P.second 0) (exchange u v J) s +
      ((∑ i ∈ univ.erase (0 : Fin 5), expect (exchange u v J) (tilt u v J s P)
        (fun σ => A.replacement u v J s l t (radii P i σ))) + Fintype.card V * Real.log (1-t)) ≤
      Real.log (familyRatio P u v J (exchange u v J) (fun _ e => p * (2^l * s e))) := by
  let f (i : Fin 5) (σ : V → Spin N) := A.replacement u v J s l t (radii P i σ)
  have hH := continuous_exchange u v J N
  have hf (i) : Continuous (f i) :=
    (continuous_price h.strength q 0 (A.loss t) (floorRadius N) _).comp (continuous_radii P i)
  have hf' : Continuous fun σ => ∑ i ∈ univ.erase (0 : Fin 5), f i σ :=
    continuous_finsetSum _ fun i _ => hf i
  have hr : Continuous (tilt u v J s P) := continuous_localRatio s
  have hp (σ) : 0 < tilt u v J s P σ :=
    zero_lt_one.trans_le (one_le_localRatio h.strength (fun _ => le_rfl) s σ)
  rw [gain_eq (P.ne 0) h.strength,ratio h.strength,← expect_sum hH hr hf,
    ← expect_const hH hr hp ((Fintype.card V:ℝ)*_),← expect_add hH hr hf' continuous_const]
  refine upper h ht ht₁ hp hr (hf'.add continuous_const) (continuous_rise h.strength P _ |>.rexp)
    (fun _ => Real.exp_pos _) (one_le_mul_of_one_le_of_one_le Closure.p_gt.le
      (one_le_pow₀ (by norm_num))) ?_
  intro σ
  have hb := le_log_trial (D := D) h.strength A.one_nonneg A.two_nonneg (radius_pos N).le
    (radius_le N) (radius_pos N).le le_rfl le_rfl (A.small h) (A.large h) P 0 l s (A := 0)
    ht ht₁ (by simp [Cost.loss]) (A.loss_nonneg h.nonneg ht ht₁.le) σ
  simp only [zero_mul,add_zero] at hb
  rw [localRatio_eq (P.ne 0),← add_assoc]
  exact hb

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Exchange
end
