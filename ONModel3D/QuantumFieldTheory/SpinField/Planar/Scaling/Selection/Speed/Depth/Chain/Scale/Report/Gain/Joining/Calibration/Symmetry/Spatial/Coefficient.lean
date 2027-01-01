module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Row

/-! The magnetic and ordinary slots have distinct meanings in a
compressed term. Average their coefficients before expanding any term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Space Group3 digit)
open Letter.Period.Magnetic.Report (Mode Fourier)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ} {Δ C : ℝ}

def motion (g : Space) : Group3 := (g,1)

variable (β : Group3 →* Equiv.Perm A) (P : Fourier m A Θ Δ C)

def mode (g : Space) := Equiv.sumCongr (Equiv.refl (Fin 2)) (β (motion g))

def size : ℝ := (Fintype.card Space : ℝ)⁻¹

theorem positive : 0 < size := by unfold size; positivity

theorem unit : size * Fintype.card Space = 1 := inv_mul_cancel₀ (by positivity)

def moved (a : A) (g : Space) (θ : Θ) : ℂ :=
  size * P.amp (β (motion g) a) θ

def amp (a : A) (x : Space × Θ) :=
  if x.2 = P.base then
    if x.1 = 1 then ∑ g : Space, moved β P a g P.base else 0
  else moved β P a x.1 x.2

def z (x : Space × Θ) (i : Grid m) (j : Mode A) :=
  P.z x.2 (digit x.1 m i) (mode β x.1 j)

theorem total (a : A) : ∑ x, ‖amp β P a x‖ ≤ C := by
  calc
    _ ≤ ∑ x : Space × Θ, ‖moved β P a x.1 x.2‖ := by
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type,sum_comm,sum_comm (s := univ) (t := univ)
        (f := fun g θ => ‖moved β P a g θ‖)]
      refine sum_le_sum fun θ _ => ?_
      by_cases h : θ = P.base
      · subst θ
        simp only [amp,ite_true]
        rw [sum_eq_single 1]
        · rw [ite_eq_left rfl]
          exact norm_sum_le _ _
        · intro g _ hg
          rw [ite_eq_right hg,norm_zero]
        simp
      exact le_of_eq (sum_congr rfl fun g _ => by simp only [amp,ite_eq_right h])
    _ = size * ∑ g : Space, ∑ θ, ‖P.amp (β (motion g) a) θ‖ := by
      simp only [Fintype.sum_prod_type,moved,norm_mul,Complex.norm_real,
        Real.norm_of_nonneg positive.le,mul_sum]
    _ ≤ size * ∑ _g : Space, C := mul_le_mul_of_nonneg_left
      (sum_le_sum fun _ _ => P.total _) positive.le
    _ = C := by rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,unit,one_mul]

theorem mass (x : Space × Θ) :
    ∑ a, amp β P a x = if x = (1,P.base) then 1 else 0 := by
  have hs (g : Space) (θ : Θ) :
      ∑ a, moved β P a g θ = size * (if θ = P.base then 1 else (0:ℂ)) := by
    rw [← P.mass]
    simp only [moved,← mul_sum,Equiv.sum_comp (β (motion g)) (fun a => P.amp a θ)]
  obtain ⟨g,θ⟩ := x
  by_cases h : θ = P.base
  · subst θ
    by_cases hg : g = 1
    · subst g
      simp only [amp,ite_true]
      rw [sum_comm]
      simp only [hs,ite_true,mul_one,sum_const,card_univ,nsmul_eq_mul]
      rw [mul_comm]
      exact_mod_cast unit
    simp [amp,hg]
  simp only [amp,Prod.mk.injEq,h,and_false,ite_false]
  rw [hs,ite_eq_right h,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
