module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Reserve
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Tube.Line

/-! Summing the cost of the screened tests over the orders. The bounds hold for every last
order, including those depending on the record radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Finset Filter

variable {κ d δ β : ℝ} {L : ℕ}

theorem sum_order {f : ℕ → ℝ} {x : ℝ} (hx : 0 ≤ x) (hL : 2 ≤ L)
    (h : ∀ r ≥ L, (r:ℝ)^2 * f r ≤ x) (J : ℕ) : ∑ r ∈ Icc L J, f r ≤ x := by
  have h₁ : (2:ℝ) ≤ L := by exact_mod_cast hL
  have h₂ := Selector.Tube.sum_inv_sq (by omega : 1 ≤ L) (J+1)
  have he : Ico L (J+1) = Icc L J := by ext r; simp
  rw [he] at h₂
  calc
    _ ≤ ∑ r ∈ Icc L J, ((r:ℝ)^2)⁻¹ * x := by
      refine sum_le_sum fun r hr => ?_
      have hl := (mem_Icc.mp hr).1
      have h₃ : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
      rw [← div_eq_inv_mul,le_div_iff₀ (by positivity),mul_comm]
      exact h r hl
    _ ≤ x := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hx (h₂.trans ((div_le_one (by linarith)).mpr h₁))

theorem sum_exp (hκ : 0 < κ) (d : ℝ) (hβ : 0 < β) (hδ : β < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ J, (∑ r ∈ Icc (firstOrder κ n) J,
      (r:ℝ)^d * Real.exp (-(r:ℝ)^δ)) ≤ Real.exp (-((n:ℝ)^κ)^β) := by
  have ht := (reserve_small one_pos (hβ.trans hδ) (2+d)).eventually_le_const one_pos
  have hx := ((tendsto_rpow_atTop (sub_pos.mpr hδ)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  obtain ⟨r₀,hr₀⟩ := (ht.and hx).exists_forall_of_atTop
  filter_upwards [(first_large hκ).eventually_ge_atTop (max 2 r₀)] with n hn J
  refine sum_order (by positivity) ((le_max_left _ _).trans hn) (fun r hr => ?_) J
  obtain ⟨h₁,h₂⟩ := hr₀ r ((le_max_right _ _).trans (hn.trans hr))
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h₃ := Real.rpow_le_rpow (by positivity) ((Nat.le_ceil ((n:ℝ)^κ)).trans
    (show (firstOrder κ n:ℝ) ≤ r from Nat.cast_le.mpr hr)) hβ.le
  have h₄ : ((n:ℝ)^κ)^β ≤ (r:ℝ)^δ / 2 := by
    change (2:ℝ) ≤ (r:ℝ)^(δ-β) at h₂
    rw [Real.rpow_sub hr',le_div_iff₀ (by positivity)] at h₂
    linarith
  simp only [reserve,depth,Real.rpow_one] at h₁
  have h₅ : Real.exp (-(r:ℝ)^δ / 2) ≤ Real.exp (-((n:ℝ)^κ)^β) := Real.exp_le_exp.mpr (by linarith)
  refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (Real.exp_pos _).le h₁).trans h₅)
  rw [mul_assoc,← Real.exp_add,Real.rpow_add hr',Real.rpow_two,show -(r:ℝ)^δ / 2 +
    -(r:ℝ)^δ / 2 = -(r:ℝ)^δ by ring]
  ring

theorem sum_pow (hκ : 0 < κ) (d : ℝ) (p : ℕ) :
    ∃ D : ℝ, ∀ᶠ n : ℕ in atTop, ∀ J, (∑ r ∈ Icc (firstOrder κ n) J,
      (r:ℝ)^d * (r:ℝ)^(-D)) ≤ (n:ℝ)^(-(p:ℝ)) := by
  refine ⟨2 + d + p/κ,?_⟩
  filter_upwards [(first_large hκ).eventually_ge_atTop 2,eventually_ge_atTop 1] with n hn hn' J
  refine sum_order (by positivity) hn (fun r hr => ?_) J
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have h₁ : (n:ℝ)^κ ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr hr)
  rw [← Real.rpow_two,← Real.rpow_add hr',← Real.rpow_add hr',show (2:ℝ) +
    (d + -(2+d+p/κ)) = -(p/κ) by ring]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (neg_nonpos.mpr (by positivity))).trans_eq ?_
  rw [← Real.rpow_mul h₀.le,mul_neg,mul_div_cancel₀ _ hκ.ne']

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
