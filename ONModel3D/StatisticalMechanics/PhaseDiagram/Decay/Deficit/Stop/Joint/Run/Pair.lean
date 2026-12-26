module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Run.Stable
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Cost.Result

/-! The paired insertion estimate on the actual walk. Its mixed remainder costs only a lower bound on the number of reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance

open MeasureTheory Finset Ladder Endpoint Report
open Joint (Mark Layout Warm Guard Fence Cover)
open Joint.Control (Setup)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m : ℕ} {A s w τ C p δ D : ℝ} {I : Type} [Fintype I]
  {P : Protocol ↥(slab s w R) K} {𝒯 : Test i j ν R L J A P I}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {r : Rate} {F : Factor A C p} {E : Setup 𝒯 g m (r.y/4)}

namespace Run

variable (H : Run r E F δ D τ) {S : Low.Stop E.board.T}
  {b : ℝ}
local notation "γ" => One.rate P (unit i j ν R)
local notation "v" => P.keepDrift (signal i j _) (g K)
local notation "B₀" => H.scalar S

def Paired (H : Run r E F δ D τ) (Z : ℝ) : Prop :=
  ∀ {S : Low.Stop E.board.T} {act : ℕ → Record K → Prop},
    (∀ k < K, ∀ ξ, k < S.time ξ ↔ Schatten.live act k ξ) →
    (∀ k : Fin K, ∀ ξ, k.val < S.time ξ → E.board.T.wide k.val ξ (fun _ => 1) ≤ 2) →
    ∀ {b : ℝ}, H.Prior S b → H.LowPrice S b →
      Joint.LowerBound S E.board.Q P.site m J E.board.Λ γ p δ b r.y ∧
      (Joint.HeatBound S E.board.Q P.site m J E.board.Λ p δ b C →
        Joint.DriftBound S E.board.Q P.site m J E.board.Λ act p δ b r.y (1/10^10) Z)

omit [Fintype I] in
theorem drift_mono {act : ℕ → Record K → Prop} {Z Z' c e : ℝ}
    (h : Joint.DriftBound S E.board.Q P.site m J E.board.Λ act p δ b c (1/10^10) Z)
    (hb : 0 ≤ b) (hc : c ≤ e) (hz : Z ≤ Z') :
    Joint.DriftBound S E.board.Q P.site m J E.board.Λ act p δ b e (1/10^10) Z' := by
  intro G hG U V
  obtain ⟨x,hx,h₁,h₂⟩ := h G hG U V
  refine ⟨x,hx.mono hb hc,h₁,fun t ht i => ?_⟩
  obtain ⟨q,f,hq,h₃,h₄,h₅⟩ := h₂ t ht i
  exact ⟨q,f,hq.trans (mul_le_mul_of_nonneg_right hz (by positivity)),h₃,h₄,h₅⟩

include H in
theorem raw_le (k : Fin K) (ξ : Record K) (σ : SpinConfiguration N) :
    |E.board.T.raw k ξ σ| ≤ √(1/(m:ℝ)) := by
  change |(E.keep.walk E.reg).raw k ξ σ| ≤ _
  rw [One.raw_eq E.keep E.reg H.hY,abs_mul,abs_of_nonneg (One.rate_nonneg _ _ _ _)]
  exact (mul_le_of_le_one_right (One.rate_nonneg _ _ _ _)
    (One.scaled_le E.two E.ne H.scale _ _)).trans (Real.le_sqrt_of_sq_le (H.rate _ _))

include H in
theorem length : K = Fintype.card ↥(slab s w R) * m := by
  simpa only [Fintype.card_prod,Fintype.card_fin] using (Fintype.card_congr H.step).symm

end Run

def PairAt (r : Rate) (A C p δ Z : ℝ) (L J R m : ℕ) : Prop :=
  ∀ {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {K : ℕ} {s w τ D : ℝ} {I : Type} [Fintype I]
    {P : Protocol ↥(slab s w R) K} {𝒯 : Test i j ν R L J A P I}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}
    {F : Factor A C p} {E : Setup 𝒯 g m (r.y/4)} (H : Run r E F δ D τ), H.Paired Z

open Filter

theorem mixed_small (R : ℕ) (r : Rate) (ha : 0 < r.a) (X δ : ℝ) (hX : 0 ≤ X) :
    ∀ᶠ m : ℕ in atTop, ∀ K : ℕ, K ≤ (2*R+1)^3*m →
      X * √(1/(m:ℝ)) * (K * √(1/(m:ℝ))^2 + r.E^2) ≤ r.a * ((R:ℝ)+1)^(-2*δ) := by
  have ht := (((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt).const_mul X).mul_const
    ((((2*R+1)^3:ℕ):ℝ) + r.E^2)
  rw [Real.sqrt_zero,mul_zero,zero_mul] at ht
  filter_upwards [eventually_ge_atTop 1,ht.eventually_le_const
    (by positivity : 0 < r.a * ((R:ℝ)+1)^(-2*δ))] with m hm h K hk
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (by positivity)
  rw [Real.sq_sqrt (by positivity),mul_one_div,div_le_iff₀ (by positivity : 0 < (m:ℝ))]
  exact_mod_cast hk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Balance
end
