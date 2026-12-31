module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare.Increment
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Profile
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Continuous

/-! Changing the local field costs the ratio of its maximum and minimum
Boltzmann weights. The transverse product need not be nonnegative
pointwise, so positivity is used only for the full weighted mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare

open Filter ExternalField
open LeeYang (mean bias)

variable {N : ℕ+} {β h : ℝ} {a j : Fin N} {S Λ : Finset Site} {b w : Profile N}
open LayerBridge.Capacity (mean_sub mean_const_mul)

variable {t δ : ℝ} {H : Pattern N Λ → ℝ}

def factor (S : Finset Site) (b : Profile N) :=
  Real.exp (weight S b) / Real.exp (-weight S b)

theorem tilt_bound (hH : Continuous H) (hs : ∀ x ∉ S, b x = 0)
    (ht : t ∈ Set.Icc (0:ℝ) 1)
    {Y : Pattern N Λ → ℝ} (hY : Continuous Y) (hd : 0 ≤ δ) (hu : mean H Y ≤ δ)
    (hp : 0 ≤ mean H (fun σ =>
      (Real.exp (weight S b) - Real.exp (t * source Λ b 0 σ)) * Y σ)) :
    mean (fun σ => H σ + t * source Λ b 0 σ) Y ≤ factor S b * δ := by
  have hf := Mixed.continuous_source Λ b 0
  have hc : Continuous fun σ => Real.exp (t * source Λ b 0 σ) :=
    (continuous_const.mul hf).rexp
  simp only [sub_mul] at hp
  rw [mean_sub _ (continuous_const.fun_mul hY) (hc.fun_mul hY) hH,mean_const_mul,
    Mixed.mean_tilt hH hf] at hp
  have he := lower hH hs ht
  refine le_of_mul_le_mul_left ?_ ((Real.exp_pos _).trans_le he)
  refine (sub_nonneg.mp hp).trans ((mul_le_mul_of_nonneg_left hu
    (Real.exp_pos _).le).trans ?_)
  have hs' : 0 ≤ factor S b := by unfold factor; positivity
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right he (mul_nonneg hs' hd))
  rw [factor,← mul_assoc,mul_div_cancel₀ _ (Real.exp_pos _).ne']

theorem absorb {n M : ℕ} (hn : 0 < n) (hC : factor S b ≤ (n:ℝ)) :
    factor S b * (1/(n:ℝ)^(M+1)) ≤ 1/(n:ℝ)^M := by
  refine (mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 1/(n:ℝ)^(M+1))).trans_eq ?_
  rw [pow_succ]
  field_simp

variable {K : Type} [Fintype K] {n r : ℕ}

theorem clamp_tilt (β : ℝ) (a j : Fin N) (n : ℕ) (w b : Profile N)
    (J : K → ↥(box r) → ℝ) (t : ℝ) :
    Clamp.action β a j n r (w+t • b) J =
      fun σ => Clamp.action β a j n r w J σ + t * source (box r) b 0 σ := by
  funext σ
  rw [Clamp.action,Clamp.action,Wall.add,Wall.add,tilt,add_right_comm]

theorem free (hβ : 0 ≤ β) (haj : a ≠ j) (h : ℝ) (r : ℕ) :
    Wire.Data β a j h r (axial j h) (0 : Empty → ↥(box r) → ℝ) := by
  refine ⟨fun _ => ite_eq_right haj,fun _ _ _ => ?_,fun _ _ _ => rfl,
    fun _ _ => le_rfl,fun _ => ?_,fun _ _ _ => rfl⟩ <;> simp <;> positivity

theorem free_action (β : ℝ) (a j : Fin N) (h : ℝ) (r : ℕ) :
    Wire.action β a (box r) (axial j h) (0 : Empty → ↥(box r) → ℝ) =
      ExternalField.action β (box r) (axial j h) 0 := by
  funext σ
  simp [Wire.action,Wire.extra]

theorem near_support {S : Finset Site} :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 2*n ≤ r →
      ∀ x : ↥(box r), x.val ∈ S → PhaseDiagram.Decay.Radial.rad x.val + n ≤ r := by
  filter_upwards [eventually_ge_atTop (S.sup PhaseDiagram.Decay.Radial.rad)]
    with n hn r hr x hx
  have h₀ := (Finset.le_sup (f := PhaseDiagram.Decay.Radial.rad) hx).trans hn
  omega

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Compare
end
