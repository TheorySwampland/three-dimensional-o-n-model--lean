module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Slow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two passes through one long window. The readings first give a bound
at the size of the input distance everywhere. On a long window this is
enough at both ends to apply the bound by the detected coefficient. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion

open Filter Finset Real
open scoped Topology

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {σ : Type*} {F : Filter σ}
    {K : σ → ℕ}

omit [FiniteDimensional ℝ E] in
private theorem Detects.scale {M₀ : ℕ → E →L[ℝ] E} {γ : ℝ} {a : σ → ℤ → E} {ρ x : σ → ℝ}
    (h : Detects F K M₀ γ a ρ x) {N : ℝ} (hN : 0 < N) :
    Detects F K M₀ γ a (fun s => N*ρ s) x := by
  intro U hU A v hv hfix hA hρ
  refine h U hU A v hv hfix hA ?_
  have := hρ.const_mul N⁻¹
  rw [mul_zero] at this
  refine this.congr fun s => ?_
  rw [mul_div_assoc,inv_mul_cancel_left₀ hN.ne']

private theorem weight_ratio {γ y Y : ℝ} (hγ : 0 ≤ γ) (hy : 0 ≤ y) (hY : 0 ≤ Y) (K : ℕ) (i j : ℤ) :
    y*exp (γ*j.natAbs)+Y*exp (-(γ*(j+K))) ≤
      exp (γ*(j-i).natAbs)*(y*exp (γ*i.natAbs)+Y*exp (-(γ*(i+K)))) := by
  have h₁ : (j.natAbs:ℝ) ≤ (j-i).natAbs+i.natAbs := by
    exact_mod_cast (show j.natAbs ≤ (j-i).natAbs+i.natAbs by omega)
  have h₂ : (i:ℝ) ≤ (j-i).natAbs+j := by
    have := Int.cast_le (R := ℝ).mpr (show i ≤ ((j-i).natAbs:ℤ)+j by omega)
    rwa [Int.cast_add,Int.cast_natCast] at this
  have h₃ : exp (γ*(j-i).natAbs)*(y*exp (γ*i.natAbs)+Y*exp (-(γ*(i+K)))) =
      y*(exp (γ*(j-i).natAbs)*exp (γ*i.natAbs))+Y*(exp (γ*(j-i).natAbs)*exp (-(γ*(i+K)))) := by
    ring
  rw [h₃,← Real.exp_add,← Real.exp_add]
  refine add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hy)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hY)
  · linarith only [mul_le_mul_of_nonneg_left h₁ hγ]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hγ]

theorem refined {M : σ → ℤ → ℕ → E →L[ℝ] E} {O : σ → ℤ → ℕ → E →L[ℝ] G} {M₀ : ℕ → E →L[ℝ] E}
    {O₀ : ℕ → E →L[ℝ] G} {c C C₁ γ' γ : ℝ} (hM : Moving F K M M₀ c C) (hO : Moving F K O O₀ c C)
    (hγ' : 0 < γ') (hγ : γ' < γ) (hc : γ < c) (hC₁ : 0 < C₁) (hv : Visible M₀ O₀ γ')
    (hr : Rigid M₀ γ) {a : σ → ℤ → E} {ρ x y Y : σ → ℝ} (hρ : ∀ᶠ s in F, 0 < ρ s)
    (hx : ∀ᶠ s in F, 0 ≤ x s) (hy : ∀ᶠ s in F, ρ s ≤ y s) (hY : ∀ᶠ s in F, 0 ≤ Y s)
    (hy' : ∀ N : ℝ, ∀ᶠ s in F, N*y s ≤ ρ s*exp ((γ-γ')*(K s/2)))
    (hY' : ∀ N : ℝ, ∀ᶠ s in F, N*Y s ≤ ρ s*exp (γ'*(K s/2)))
    (he : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖residual K M a s j‖ ≤ C₁*(ρ s+Y s*exp (-(γ'*(j+K s)))))
    (ho : ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖∑ l ∈ range (j+K s).toNat, O s j l (a s (j-1-l))‖ ≤
        C₁*(y s*exp (γ'*j.natAbs)+Y s*exp (-(γ'*(j+K s)))))
    (hd : Detects F K M₀ γ a ρ x) :
    ∃ B > (0:ℝ), ∀ᶠ s in F, ∀ j : ℤ, j.natAbs ≤ K s →
      ‖a s j‖ ≤ B*(x s+ρ s)*exp (γ*j.natAbs) := by
  have hγ₀ : 0 < γ := hγ'.trans hγ
  obtain ⟨B,hB,hbound⟩ := hv.bound hM hO hγ'.le (hγ.trans hc) (a := a)
    (W := fun s j => y s*exp (γ'*j.natAbs)+Y s*exp (-(γ'*(j+K s)))) (C₁ := C₁)
    (by
      filter_upwards [hρ,hy,hY] with s h₁ h₂ h₃ j _
      have := h₁.trans_le h₂
      positivity)
    (by
      filter_upwards [hρ,hy,hY] with s h₁ h₂ h₃ i j _ _
      exact weight_ratio hγ'.le (h₁.le.trans h₂) h₃ (K s) i j)
    (by
      filter_upwards [he,hρ,hy] with s h₁ h₂ h₃ j hj
      refine (h₁ j hj).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) hC₁.le)
      exact h₃.trans (le_mul_of_one_le_right (h₂.le.trans h₃) (Real.one_le_exp (by positivity))))
    ho
  let N := 2*C₁+1
  have hN : 0 < N := by positivity
  have hfar {s : σ} {j : ℤ} (hj : K s < 2*j.natAbs) {t : ℝ} (ht : 0 ≤ t) :
      exp (t*(K s/2)) ≤ exp (t*j.natAbs) := by
    have : (K s:ℝ)/2 ≤ j.natAbs := by
      have : (K s:ℝ) ≤ 2*j.natAbs := by exact_mod_cast hj.le
      linarith only [this]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left this ht)
  obtain ⟨B',hB',hfinal⟩ := bound hM hγ₀ hc hr (a := a) (ρ := fun s => N*ρ s) (x := x)
    (hρ.mono fun s hs => mul_pos hN hs) hx
    (by
      filter_upwards [he,hρ,hY,hY' 1] with s h₁ h₂ h₃ h₄ j hj
      have hone : 1 ≤ exp (γ*j.natAbs) := Real.one_le_exp (by positivity)
      have hrest : Y s*exp (-(γ'*(j+K s))) ≤ ρ s*exp (γ*j.natAbs) := by
        have hjK : (0:ℝ) ≤ j+K s := by exact_mod_cast (show 0 ≤ j+(K s:ℤ) by omega)
        rw [one_mul] at h₄
        by_cases hh : K s < 2*j.natAbs
        · refine (mul_le_of_le_one_right h₃ (Real.exp_le_one_iff.mpr (by
            linarith only [mul_nonneg hγ'.le hjK]))).trans (h₄.trans
              (mul_le_mul_of_nonneg_left ((hfar hh hγ'.le).trans ?_) h₂.le))
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hγ.le (Nat.cast_nonneg _))
        · have hhalf : (K s:ℝ)/2 ≤ j+K s := by
            have : (K s:ℝ) ≤ 2*(j+K s) := by exact_mod_cast (show (K s:ℤ) ≤ 2*(j+K s) by omega)
            linarith only [this]
          refine (mul_le_mul_of_nonneg_right h₄ (Real.exp_pos _).le).trans ?_
          rw [mul_assoc,← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hone) h₂.le
          exact Real.exp_le_one_iff.mpr (by linarith only [mul_le_mul_of_nonneg_left hhalf hγ'.le])
      refine (h₁ j hj).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (le_mul_of_one_le_right h₂.le hone) hrest) hC₁.le).trans ?_)
      have : 0 ≤ ρ s*exp (γ*j.natAbs) := by positivity
      unfold N
      linarith only [this])
    (by
      filter_upwards [hbound,hρ,hY,hy' (2*B),hY' (2*B),hy] with s h₁ h₂ h₃ h₄ h₅ h₆ j hj hh
      have hjK : (0:ℝ) ≤ j+K s := by exact_mod_cast (show 0 ≤ j+(K s:ℤ) by omega)
      have h₇ : 2*B*(y s*exp (γ'*j.natAbs)) ≤ ρ s*exp (γ*j.natAbs) := by
        rw [← mul_assoc]
        refine (mul_le_mul_of_nonneg_right (h₄.trans (mul_le_mul_of_nonneg_left
          (hfar hh (sub_nonneg.mpr hγ.le)) h₂.le)) (Real.exp_pos _).le).trans_eq ?_
        rw [mul_assoc,← Real.exp_add]
        congr 2
        ring
      have h₈ : 2*B*(Y s*exp (-(γ'*(j+K s)))) ≤ ρ s*exp (γ*j.natAbs) := by
        rw [← mul_assoc]
        refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
          linarith only [mul_nonneg hγ'.le hjK]))).trans (h₅.trans
            (mul_le_mul_of_nonneg_left ((hfar hh hγ'.le).trans ?_) h₂.le))
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hγ.le (Nat.cast_nonneg _))
      refine (h₁ j hj).trans (le_trans (b := ρ s*exp (γ*j.natAbs)) ?_ ?_)
      · linarith only [h₇,h₈]
      · refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h₂.le ?_) (Real.exp_pos _).le
        unfold N
        linarith only [hC₁])
    (hd.scale hN)
  refine ⟨B'*max 1 N,by positivity,?_⟩
  filter_upwards [hfinal,hρ,hx] with s h₁ h₂ h₃ j hj
  refine (h₁ j hj).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB'.le
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left h₃ (le_max_left _ _))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) h₂.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion
end
