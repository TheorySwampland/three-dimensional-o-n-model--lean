module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Matrix.Cross

/-! Interpolation at seven halves between the unmarked box bound and the fourth
Schatten norm, as used in slow/cap.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset Matrix Table.Partition

variable {m n : Type} [Fintype m] [Fintype n]

theorem seventh [DecidableEq n] (M : Matrix m n ℝ) :
    Schatten.norm (7/2) M ≤ Schatten.norm (13/4) M ^ (13/21:ℝ) *
      Schatten.norm 4 M ^ (8/21:ℝ) := by
  have hn (p : ℝ) := Schatten.norm_nonneg p M
  have hx (i) := Schatten.singular_nonneg M i
  refine (Real.rpow_le_rpow_iff (hn _) (mul_nonneg (Real.rpow_nonneg (hn _) _)
    (Real.rpow_nonneg (hn _) _)) (by norm_num : (0:ℝ) < 7/2)).mp ?_
  rw [Schatten.norm_rpow (by norm_num),Real.mul_rpow (Real.rpow_nonneg (hn _) _)
    (Real.rpow_nonneg (hn _) _),← Real.rpow_mul (hn _),← Real.rpow_mul (hn _)]
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (f := fun i => Schatten.singular M i ^ (13/6:ℝ))
    (g := fun i => Schatten.singular M i ^ (4/3:ℝ)) univ
    (by constructor <;> norm_num : Real.HolderConjugate (3/2) 3)
    (fun i _ => Real.rpow_nonneg (hx _) _) (fun i _ => Real.rpow_nonneg (hx _) _)
  have e (i) : Schatten.singular M i ^ (13/6:ℝ) * Schatten.singular M i ^ (4/3:ℝ) =
      Schatten.singular M i ^ (7/2:ℝ) := by
    rw [← Real.rpow_add_of_nonneg (hx _) (by norm_num) (by norm_num)]
    norm_num
  simp_rw [e,← Real.rpow_mul (hx _),
    show (13:ℝ)/6 * (3/2) = 13/4 by norm_num,show (4:ℝ)/3 * 3 = 4 by norm_num] at h
  rw [← Schatten.norm_rpow (by norm_num : (0:ℝ) < 13/4),
    ← Schatten.norm_rpow (by norm_num : (0:ℝ) < 4),
    ← Real.rpow_mul (hn _),← Real.rpow_mul (hn _)] at h
  convert h using 3 <;> norm_num

theorem Cross.seventh {M : m → n → ℝ} {a b : ℝ}
    (h : Cross (13/4) M a) (h' : Cross 4 M b) :
    Cross (7/2) M (a^(13/21:ℝ)*b^(8/21:ℝ)) := by
  intro _
  exact (Terminal.seventh _).trans
    (mul_le_mul (Real.rpow_le_rpow (Schatten.norm_nonneg _ _) h (by norm_num))
      (Real.rpow_le_rpow (Schatten.norm_nonneg _ _) h' (by norm_num))
        (Real.rpow_nonneg (Schatten.norm_nonneg _ _) _)
        (Real.rpow_nonneg ((Schatten.norm_nonneg _ _).trans h) _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
