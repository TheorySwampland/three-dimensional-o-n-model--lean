module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Pinch
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! Both window gains and the fixed cuts for a static component. All estimates use the
same coefficient multiplying the phase bound. See positive/pinch.md (6) and
positive/insert.md (3), (7), (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
  (Scale NewGain SumGain)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
  (divide refined Ready Adapted)

variable {V C Ω : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype Ω]
  {T : Schatten.Tree Ω} {K m d J ℓ : ℕ} {Λ : Scale V} {l a θ γ σ x E : ℝ}
  {site : Fin K → V} {step : V × Fin m ≃ Fin K} {τ : Ω → ℕ} {w : Ω → Fin K → ℝ}
  {e : (Fin d → V) ≃ C} {p : C → V} {A : Ω → Fin m → Matrix V C ℝ}
  {I : Option (Set V)}

/-- The schedule, the raw gain, and the estimates on all static phase matrices. -/
structure Phase (site : Fin K → V) (step : V × Fin m ≃ Fin K) (τ : Ω → ℕ) (w : Ω → Fin K → ℝ)
    (e : (Fin d → V) ≃ C) (p : C → V) (A : Ω → Fin m → Matrix V C ℝ)
    (Λ : Scale V) (l a θ γ : ℝ) : Prop where
  count : K ≤ m^2
  pos : 0 < m
  nonneg : 0 ≤ l
  gain : ∀ ω j, w ω j ^ 2 ≤ l/m
  rate : 0 ≤ γ
  rate_le : γ ≤ 1/4
  power : 0 ≤ θ
  power_le : θ ≤ 1
  bound : ∀ ω, Pinched Λ p (A ω) a θ γ

/-- The family of static observations. -/
def frozen (site : Fin K → V) (step : V × Fin m ≃ Fin K) (τ : Ω → ℕ) (w : Ω → Fin K → ℝ)
    (e : (Fin d → V) ≃ C) (p : C → V) (A : Ω → Fin m → Matrix V C ℝ)
    (I : Option (Set V)) (ω : Ω) := phase site step (τ ω) (w ω) e p (A ω) I

variable (H : Phase site step τ w e p A Λ l a θ γ)

include H in
omit [Fintype Ω] in
theorem Phase.norm_le (ω : Ω) (I : Option (Set V)) :
    norm 4 (frozen site step τ w e p A I ω) ≤ √2 * √l * size p (A ω) I :=
  norm_phase _ _ _ _ _ _ _ _ H.nonneg (H.gain ω)

include H in
theorem Phase.ready
    (hk : Adapted T K Fin.val (frozen site step τ w e p A I))
    (hx : 0 < x) (hx1 : x ≤ 1) (hσ : 0 ≤ σ) (he : 2*σ ≤ θ)
    (hI : ∀ ω, size p (A ω) I ≤ a * x^θ) :
    Ready T K (refined (divide step (height Λ)) K) γ Fin.val (frozen site step τ w e p A I)
      (fun _ => phasePrice l a * x^σ) := by
  refine ⟨hk,fun ω => ?_,.inr fun ω M hM => ?_⟩
  · have ha := (H.bound ω).nonneg
    refine (H.norm_le ω I).trans ((mul_le_mul_of_nonneg_left (hI ω) (by positivity)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul (phasePrice_plain ha l) (Real.rpow_le_rpow_of_exponent_ge hx hx1 (by linarith))
      (by positivity) (by unfold phasePrice; positivity)
  · have ha := (H.bound ω).nonneg
    refine (phase_divided site step (τ ω) (w ω) e p (A ω) I (height Λ) H.count H.pos H.nonneg
      (H.gain ω) H.rate H.rate_le ha (H.bound ω).face (hI ω) hM).trans ?_
    exact pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (phasePrice_mark ha l hx hx1 he) (by positivity)) 4

include H in
omit [Fintype Ω] in
theorem Phase.local_bound (ω : Ω) :
    Local Λ 4 (fun I => frozen site step τ w e p A I ω) (√2 * √l * a) θ := by
  have h₁ : 0 ≤ √2 * √l := by positivity
  refine ⟨(H.norm_le ω _).trans (mul_le_mul_of_nonneg_left (H.bound ω).plain h₁),
    fun k hk c hc => ?_⟩
  rw [mul_assoc (√2 * √l)]
  exact (H.norm_le ω _).trans (mul_le_mul_of_nonneg_left ((H.bound ω).mark k hk c hc) h₁)

include H in
omit [Fintype Ω] in
theorem Phase.quad_bound (ω : Ω) (k : ℕ) (hk : 2^k ≤ Λ.T+1) :
    Low.quad (fun c : Fin (2^k) => norm 4 (frozen site step τ w e p A (some (zone Λ k c)) ω)) ≤
      √2 * √l * a * (((1:ℝ)/2)^k)^γ := by
  have h₁ : 0 ≤ √2 * √l := by positivity
  have h₂ := Low.quad_mono (fun c : Fin (2^k) => norm_nonneg 4
    (frozen site step τ w e p A (some (zone Λ k c)) ω)) fun c => H.norm_le ω (some (zone Λ k c))
  rw [Low.quad_smul h₁] at h₂
  rw [mul_assoc (√2 * √l)]
  exact h₂.trans (mul_le_mul_of_nonneg_left ((H.bound ω).sum k hk) h₁)

variable [NeZero d]

include H in
omit [Fintype Ω] in
theorem Phase.newGain (hr : RankPlan Λ J ℓ) (hd : d ≤ 6)
    (hm : ∀ ω, MarkedColumns fun I => frozen site step τ w e p A I ω) (ω : Ω) :
    NewGain (fine K Λ) (rankBase Λ) ℓ 4 (frozen site step τ w e p A none ω)
      (phasePrice l a) (Λ.A/2 * θ) := by
  have h₁ := H.local_bound ω
  exact ((hm ω).newGain hr hd (by norm_num : (1:ℝ) < 4) H.power le_rfl h₁.1 h₁.2).mono
    (rankBase_pos Λ) (phasePrice_bound (H.bound ω).nonneg H.power_le l) le_rfl

include H in
omit [Fintype Ω] in
theorem Phase.sumGain (hr : RankPlan Λ J ℓ) (hd : d ≤ 6)
    (hm : ∀ ω, MarkedColumns fun I => frozen site step τ w e p A I ω)
    (he : ((d:ℝ)+3)/2 ≤ Λ.A/2 * γ) (ω : Ω) :
    SumGain (fine K Λ) (rankBase Λ) ℓ (frozen site step τ w e p A none ω)
      (phasePrice l a) (((d:ℝ)+3)/2) := by
  exact ((hm ω).sumGain hr hd H.rate he (H.local_bound ω).1 (H.quad_bound ω)).mono
    (rankBase_pos Λ) (phasePrice_bound (H.bound ω).nonneg (H.rate_le.trans (by norm_num)) l) le_rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
