module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Kernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded scalar test and its measured charge differ by a small relative error and a uniform additive error. The first absolute moment is recovered by absorption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

variable {Ω : Type} [Fintype Ω] [Fintype I]
    {Q Q' : Model Ω} {P : Kernel Ω I}
    {f g : I → Direction} {a b : I → ℝ}

def mass (Q : Model Ω) (P : Kernel Ω I) (a : I → ℝ) := ∑ i, Q.charge P i * |a i|

theorem mass_nonneg (Q : Model Ω) (P : Kernel Ω I) (a : I → ℝ) :
    0 ≤ mass Q P a := sum_nonneg fun i _ => mul_nonneg (Q.charge_nonneg P i) (abs_nonneg _)

theorem scalar_error (hR : 1 ≤ R) (hq : Q.Faithful P k (t*R) δ η)
    (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) :
    |row Q P k t a - ∑ i, Q.charge P i*a i| ≤ δ * mass Q P a + η*B := by
  let v := fun i => C (a i)
  have hh (i) : testNorm k (t*R) (v i) = |a i| := by rw [testNorm,radius_C,realNorm_eq]
  have he := hq v B hB fun i => (hh i).trans_le (ha i)
  have hm : Q.mean P v = C (∑ i, Q.charge P i*a i) := by simp only [Model.mean,v,map_sum,map_mul]
  have hv := (bound hR k t _).trans he
  rw [Read.sub,hm,Read.const] at hv
  simp only [Model.fare,hh] at hv
  exact hv

theorem row_bound (hR : 1 ≤ R) (hq : Q.Faithful P k (t*R) δ η)
    (hd : δ ≤ 1) (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) :
    |row Q P k t a| ≤ 2*mass Q P a + η*B := by
  have hh : |∑ i, Q.charge P i * a i| ≤ mass Q P a := by
    refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun i _ => ?_)
    rw [abs_mul,abs_of_nonneg (Q.charge_nonneg ..)]
  have hu := (abs_add_le _ _).trans (add_le_add (scalar_error hR hq hB ha) hh)
  rw [sub_add_cancel] at hu
  linarith only [hu,mul_le_mul_of_nonneg_right hd (mass_nonneg Q P a)]

theorem absorb (hR : 1 ≤ R) (hq : Q.Faithful P k (t*R) δ η)
    (hd : δ ≤ 1/2) (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B)
    (he : ∀ b : I → ℝ, (∀ i, |b i| ≤ 1) → |row Q P k t (a*b)| ≤ E) :
    mass Q P a ≤ 2*(E + η*B) := by
  let b := fun i => if a i < 0 then (-1:ℝ) else 1
  have hb (i) : |b i| ≤ 1 := by unfold b; split <;> simp
  have h₁ : a*b = fun i => |a i| := by
    funext i
    rw [Pi.mul_apply]
    dsimp only [b]
    split
    · next h => rw [mul_neg_one,abs_of_neg h]
    next h => rw [mul_one,abs_of_nonneg (le_of_not_gt h)]
  have h₂ := he b hb
  rw [h₁] at h₂
  have h₃ := scalar_error (a := fun i => |a i|) hR hq hB
    (fun i => (abs_abs _).trans_le (ha i))
  simp only [mass,abs_abs] at h₃
  change |_ - mass Q P a| ≤ δ * mass Q P a + η*B at h₃
  linarith only [le_trans (le_abs_self _) h₂,le_trans (neg_le_abs _) h₃,
    mul_le_mul_of_nonneg_right hd (mass_nonneg Q P a)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
