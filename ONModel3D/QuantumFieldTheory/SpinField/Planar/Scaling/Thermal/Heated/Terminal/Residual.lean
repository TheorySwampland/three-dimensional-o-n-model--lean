module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Error

/-! A common elimination polynomial for the two terminal columns.
The residual allowance is split equally between their endpoint
errors. Every zero shared by the two tests keeps its multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Heat.Dyadic Set

def Residual (f g : ℕ → ℝ) (s : ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∃ r : List ℝ, Stable r ∧ r.length ≤ m ∧ price r ≤ K ∧
    Remainder r f (s^(-(11:ℝ))/4) (1/2) ∧ Remainder r g (s^(-(11:ℝ))/4) (1/2)

variable {f g F G : ℕ → ℝ} {L J R D K W s α ρ : ℝ} {m : ℕ}

private theorem error {r u : List ℝ} (hs : 1 ≤ s) (hK : 1 ≤ K) (hsK : 4*K ≤ s)
    (hJ : 1 ≤ J) (hρ : 0 < ρ) (hρ' : ρ ≤ s ^ (-α)) (hpay : W+D+13 ≤ α*J)
    (hr : Stable r) (hu : Stable u) (huK : price u ≤ K)
    (hL : L ∈ Icc (0:ℝ) (s ^ W)) (he : ∀ j, f j = L * F j)
    (hF : Remainder r F (K*s^D*ρ^J) (1/2)) :
    Remainder (r ++ u) f (s ^ (-(11:ℝ))/4) (1/2) := by
  have hc := combined_error hs hK hsK hρ hρ' hJ hL.2 hL.2 hpay hu hu huK huK
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1-1/2)] at hc
  have hlo : price u * (L * (K*s^D*ρ^J)) ≤ s^(-(11:ℝ))/4 := by linarith only [hc]
  intro j
  exact ((rescale hr hF hL.1 he).append hu (by constructor <;> norm_num) j).trans
    (mul_le_mul_of_nonneg_right hlo (by positivity))

theorem synchronize (hs : 1 ≤ s) (hK : 1 ≤ K) (hsK : 4*K ≤ s)
    (hJ : 1 ≤ J) (hρ : 0 < ρ) (hρ' : ρ ≤ s ^ (-α)) (hpay : W+D+13 ≤ α*J)
    (hL : L ∈ Icc (0:ℝ) (s ^ W)) (hR : R ∈ Icc (0:ℝ) (s ^ W))
    (hf : ∀ j, f j = L * F j) (hg : ∀ j, g j = R * G j)
    (hF : Stencil F ρ J (K*s^D) m K) (hG : Stencil G ρ J (K*s^D) m K) :
    Residual f g s (m+m) (K*K) := by
  have hp := zero_lt_one.trans_le hs
  have hk := zero_lt_one.trans_le hK
  obtain ⟨r,hr,hrm,hrK,hu⟩ := hF.geometric hρ hJ (by positivity)
  obtain ⟨v,hv,hvm,hvK,hw⟩ := hG.geometric hρ hJ (by positivity)
  refine ⟨r ++ v,hr.append hv,by rw [List.length_append]; exact Nat.add_le_add hrm hvm,
    ?_,error hs hK hsK hJ hρ hρ' hpay hr hv hvK hL hf hu,?_⟩
  · rw [price_append]
    exact mul_le_mul hrK hvK (zero_le_one.trans (price_ge hv)) hk.le
  intro j
  rw [commute r v]
  exact error hs hK hsK hJ hρ hρ' hpay hv hr hrK hR hg hw j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
