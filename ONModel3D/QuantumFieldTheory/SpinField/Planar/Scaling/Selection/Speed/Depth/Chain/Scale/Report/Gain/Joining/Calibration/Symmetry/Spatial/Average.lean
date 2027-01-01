module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial.Coefficient

/-! The unique constant mode stays at a single index. Its
coefficient is the sum of the displaced constant coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Space Group3 digit)
open Letter.Period.Magnetic.Report (Mode Fourier)
open Letter.Period.Magnetic.Packing (Grid)
open scoped Classical

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ} {Δ C : ℝ}
    (β : Group3 →* Equiv.Perm A) (P : Fourier m A Θ Δ C)

def average : Fourier m A (Space × Θ) Δ C where
  base := (1,P.base)
  amp := amp β P
  z := z β P
  total := total β P
  mass x := by rw [mass β P]; split <;> simp_all
  zero i := funext fun j => by unfold z; rw [P.zero]; rfl
  slope x i j := P.slope x.2 (digit x.1 m i) j
  remainder x i a := P.remainder x.2 (digit x.1 m i) (β (motion x.1) a)

theorem expand (a : A) (f : (Grid m → Mode A → ℂ) → ℂ) :
    ∑ x, (average β P).amp a x * f ((average β P).z x) =
      size * ∑ g : Space, ∑ θ, P.amp (β (motion g) a) θ * f (z β P (g,θ)) := by
  have hz (g : Space) : z β P (g,P.base) = 0 := by
    funext i j
    unfold z
    rw [P.zero]
    rfl
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  simp only [mul_sum,← mul_assoc]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun θ _ => ?_
  by_cases h : θ = P.base
  · subst θ
    change ∑ g : Space, amp β P a (g,P.base) * f (z β P (g,P.base)) = _
    simp only [amp,hz,ite_true]
    rw [sum_eq_single 1]
    · rw [ite_eq_left rfl,sum_mul]
      rfl
    · intro g _ hg
      rw [ite_eq_right hg,zero_mul]
    simp
  exact sum_congr rfl fun g _ => by simp only [average,amp,ite_eq_right h,moved]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Spatial
end
