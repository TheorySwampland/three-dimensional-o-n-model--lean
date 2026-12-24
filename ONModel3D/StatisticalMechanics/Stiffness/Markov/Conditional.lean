module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Weight
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Moment
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Exchange
import Mathlib.Tactic

/-! The mean conditional covariance of two readings of separate groups of spins,
given the spins of a third set, is bounded by the marked paths between the
neighbors of the two groups in the field of all these spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open MeasureTheory LeeYang LayerBridge.Capacity

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {h : V → SpinSpace N} {S A B U : Finset V}

theorem conditional_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hK : HasPathBound N (off J (U : Set V))) (hU : U = S ∪ A ∪ B) (hAS : Disjoint A S)
    (hBS : Disjoint B S) (hBA : Disjoint B A) (hAB : ∀ x ∈ A, ∀ z ∈ B, J x z = 0)
    (hs : ∀ x ∉ U, (∀ z ∈ A, J x z = 0) ∨ ∀ z ∈ B, J x z = 0)
    {F G : (V → Spin N) → ℝ} {a b : ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFd : DependsOn F (A : Set V)) (hGd : DependsOn G (B : Set V)) (ha : ∀ σ, |F σ| ≤ a)
    (hb : ∀ σ, |G σ| ≤ b) :
    |(∫ σ, F σ * G σ * Real.exp (spins J h σ) ∂prior V N) -
      ∫ ξ, moment J h S F ξ * moment J h S G ξ / moment J h S (fun _ => 1) ξ ∂prior V N| ≤
      2 * a * b * cost J U A B *
        ∫ σ, bridge J h U A B σ * Real.exp (spins J h σ) ∂prior V N := by
  have hSU : S ⊆ U := fun x hx => by simp [hU,hx]
  have hAU : A ⊆ U := fun x hx => by simp [hU,hx]
  have hBU : B ⊆ U := fun x hx => by simp [hU,hx]
  have hread {T : Finset V} (hT : Disjoint T S) (hTU : T ⊆ U) {K : (V → Spin N) → ℝ}
      (hK : DependsOn K (T : Set V)) :
      (∀ η ξ, K (splice S η ξ) = K η) ∧ ∀ η σ, K (splice U η σ) = K σ := by
    refine ⟨fun η ξ => hK fun x hx => ?_,fun η σ => hK fun x hx => ?_⟩
    · simp [splice,Finset.disjoint_left.mp hT hx]
    · simp [splice,hTU hx]
  have hFG₀ : Continuous fun σ => F σ * G σ := hF.mul hG
  obtain ⟨hF₁,hF₂⟩ := hread hAS hAU hFd
  obtain ⟨hG₁,hG₂⟩ := hread hBS hBU hGd
  have hsp (ξ : V → Spin N) : Continuous fun σ : V → Spin N => splice S σ ξ :=
    (continuous_splice S).comp (continuous_id.prodMk continuous_const)
  let H (ξ σ : V → Spin N) := outer J h U (splice S σ ξ)
  let L (ξ σ : V → Spin N) := cost J U A B * bridge J h U A B (splice S σ ξ)
  have hH (ξ) : Continuous (H ξ) := (continuous_outer J h U).comp (hsp ξ)
  have hL (ξ) : Continuous (L ξ) :=
    continuous_const.mul ((continuous_bridge hJ0 h U A B).comp (hsp ξ))
  have hm (ξ : V → Spin N) {K : (V → Spin N) → ℝ} (hKc : Continuous K)
      (h₁ : ∀ η ξ, K (splice S η ξ) = K η) (h₂ : ∀ η σ, K (splice U η σ) = K σ) :
      moment J h S K ξ = ∫ σ, K σ * Real.exp (H ξ σ) ∂prior V N := by
    simp only [moment,h₁]
    exact integral_outer hJ hSU ξ hKc h₂
  have hpoint (ξ : V → Spin N) : |moment J h S (fun σ => F σ * G σ) ξ -
      moment J h S F ξ * moment J h S G ξ / moment J h S (fun _ => 1) ξ| ≤
        2 * a * b * ∫ σ, L ξ σ * Real.exp (H ξ σ) ∂prior V N := by
    have hz := LeeYang.partition_pos (hH ξ)
    have h₁ := abs_covariance_le_exchange (B := B) (hH ξ) hF hG (hL ξ) ha hb
      (fun σ τ => hFd fun x hx => by simp [splice,Finset.disjoint_right.mp hBA hx])
      (fun σ τ => hGd fun x hx => by simp [splice,Finset.mem_coe.mp hx])
      fun σ τ => outer_exchange hJ hJ0 hK hU hAS hBS hBA hAB hs ξ σ τ
    have e₁ : moment J h S (fun _ => 1) ξ = partition (H ξ) := by
      rw [hm ξ continuous_const (fun _ _ => rfl) fun _ _ => rfl]
      simp only [one_mul]
      rfl
    have e₂ : covariance (H ξ) F G = (moment J h S (fun σ => F σ * G σ) ξ -
        moment J h S F ξ * moment J h S G ξ / moment J h S (fun _ => 1) ξ) / partition (H ξ) := by
      rw [e₁,hm ξ hFG₀ (fun η ξ => by rw [hF₁,hG₁]) fun η σ => by rw [hF₂,hG₂],
        hm ξ hF hF₁ hF₂,hm ξ hG hG₁ hG₂,covariance,mean,mean,mean]
      field_simp
    rw [e₂,abs_div,abs_of_pos hz,mean,← mul_div_assoc] at h₁
    exact (div_le_div_iff_of_pos_right hz).mp h₁
  have hquot : Continuous fun ξ => moment J h S F ξ * moment J h S G ξ /
      moment J h S (fun _ => 1) ξ := ((continuous_moment J h S hF).mul
    (continuous_moment J h S hG)).div (continuous_moment J h S continuous_const)
      fun ξ => (moment_one_pos J h S ξ).ne'
  have hFG := continuous_moment J h S hFG₀
  have hLm (ξ : V → Spin N) : (∫ σ, L ξ σ * Real.exp (H ξ σ) ∂prior V N) =
      cost J U A B * moment J h S (bridge J h U A B) ξ := by
    rw [moment,← integral_const_mul]
    refine (integral_outer hJ hSU ξ (hL ξ) fun η σ => ?_).symm.trans
      (integral_congr_ae (.of_forall fun σ => mul_assoc _ _ _))
    refine congrArg (cost J U A B * ·) (bridge_congr fun x hx => ?_)
    by_cases hxS : x ∈ S <;> simp [splice,hx,hxS]
  have e : (∫ σ, F σ * G σ * Real.exp (spins J h σ) ∂prior V N) =
      ∫ ξ, moment J h S (fun σ => F σ * G σ) ξ ∂prior V N :=
    (integral_moment J h S hFG₀).symm
  have hbr := continuous_moment J h S (continuous_bridge hJ0 h U A B)
  rw [e,← integral_sub (integrable_prior hFG) (integrable_prior hquot)]
  have hbr' : Continuous fun ξ => 2 * a * b * (cost J U A B * moment J h S (bridge J h U A B) ξ) :=
    continuous_const.mul (continuous_const.mul hbr)
  refine abs_integral_le_integral_abs.trans ((integral_mono (integrable_prior (hFG.sub hquot)).abs
    (integrable_prior hbr') fun ξ => (hpoint ξ).trans_eq (by rw [hLm])).trans_eq ?_)
  rw [integral_const_mul,integral_const_mul,integral_moment J h S (continuous_bridge hJ0 h U A B)]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
