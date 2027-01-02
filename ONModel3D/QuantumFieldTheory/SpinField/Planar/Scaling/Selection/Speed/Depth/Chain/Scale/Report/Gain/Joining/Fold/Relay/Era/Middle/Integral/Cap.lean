module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Price
import Mathlib.Tactic.Positivity

/-! Bound even a discarded cell by comparing the retained physical convolution with its empty prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Filter Asymptotics Meet Network Real
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {j b J C d D M k q : ℕ} {v : ℤ}
    {w : ℕ → ℝ} {l : Filter ℕ} {G L δ σ χ W ρ A : ℝ}

open PowerSeries WordJet
variable {Ω : Type} [Fintype Ω] [Fintype κ] {S : System Ω κ} {O X : Ω → Direction}
    {B R P : ℝ} {n m : ℕ} {Y : Direction}


variable {E : ℝ}

def Capped (F : Flow.Frame κ) (G L W E : ℝ) (j k : ℕ) (Y : Direction) : Prop :=
  ∀ q ≤ k, |coeff q (PowerSeries.C ((F.period^j)^3) * Y)| ≤
    E + 2 * exp (overhead F G L * W)

theorem cap (hp : Priced F ρ χ G L W σ E j J k m) (hρ : 0 < ρ) (hd : ρ < 1)
    (hm : m ≤ n) (hv : (v.natAbs:ℝ) ≤ L*W)
    (ha : ∀ q ≤ k, Estimate S B R O X n q ρ (allowance G W*exp (4*σ*J)))
    (he : Approximation F S B R O X Y j n m k v E) :
    Capped F G L W E j k Y := by
  have hσ := hp.positive
  have hu := one_le_mul_of_one_le_of_one_le (allowance_one hp.extent hp.room)
    (Real.one_le_exp_iff.mpr (show 0 ≤ 4*σ*J by positivity))
  intro q hq
  let α := ((F.period^v)^3)⁻¹
  let A := coeff q (Lag.observed S B R O X n)
  let f := fun t => recent (arm S B O n) (value S B R X n) t q
  have ht (t : ℕ) (ht : t ≤ n) : |α*A-α*f t| ≤ exp (overhead F G L * W) := by
    rw [← mul_sub,abs_mul]
    refine (mul_le_mul_of_nonneg_left (tail S B R O X n q ht hρ.le hd hu (ha q hq))
      (abs_nonneg α)).trans ?_
    refine (discarded (F := F) (G := G) hρ hd hp.dilated hp.column hq hv t).trans ?_
    exact mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ hρ.le hd.le)
  have h₀ := ht 0 (Nat.zero_le _)
  have h₁ := ht m hm
  have hz : f 0 = 0 := by simp [f,recent]
  rw [hz,mul_zero,sub_zero] at h₀
  have h₂ : |α*f m| ≤ 2 * exp (overhead F G L * W) := by
    rw [two_mul]
    have hh := abs_sub_le (α*f m) (α*A) 0
    rw [sub_zero,sub_zero,abs_sub_comm] at hh
    exact hh.trans (add_le_add h₁ h₀)
  have hh := abs_sub_le (coeff q (PowerSeries.C ((F.period^j)^3)*Y)) (α*f m) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add (he q hq) h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
