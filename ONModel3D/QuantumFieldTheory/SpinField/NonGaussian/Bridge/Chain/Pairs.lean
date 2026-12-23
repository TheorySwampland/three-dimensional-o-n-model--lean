module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Damage
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Fifth

/-! The mass of two chains in one window as a further reading of the residual graph. A complete bridge lowers it on average by at most twice the window variance times the mean loss of one chain, for every weak outer leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector Projection
open StatisticalMechanics.LeeYang (mean projection)
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r w : I → ℝ} {a : I}
    {D Y : Finset I} {m t e C : ℝ} {n k : ℕ} {P : List I → Prop}

theorem inserted_five (w q : I → ℝ) (a : I) :
    inserted g w q a 5 = 5/16 * carry g w 2 a q := by
  have he : (2:ℝ)^5 * inserted g w q a 5 = ((5:ℕ).choose 2:ℝ) * carry g w 2 a q :=
    odd g w q 2 a
  norm_num [Nat.choose] at he
  linarith only [he]

theorem weak_pair (hw : 0 ≤ w) (q : I → ℝ) (a : I) :
    spread g w q a * family g w 2 q - carry g w 2 a q/6 ≤
      2 * variance g w q * (spread g w q a * variance g w q - carry g w 1 a q/2) := by
  have h₀ : 0 ≤ (Pi.single a 1 : I → ℝ) := by
    intro i
    simp [Pi.single_apply]
    split <;> simp
  have : Nonempty I := ⟨a⟩
  have h := LeeYang.Pole.one_leg_five (LY.admits g q) (profile_nonneg hw q) (profile_nonneg h₀ q)
  have he : moments g w q 4/24 * inserted g w q a 1 - inserted g w q a 5/120 ≤
      moments g w q 2/2 * (moments g w q 2/2 * inserted g w q a 1 - inserted g w q a 3/6) := h
  rw [second,fourth,first,third,inserted_five] at he
  linarith only [he]

theorem carry_two (hq : 0 ≤ q) (a : I) (D : Finset I) :
    carry g (flat D) 2 a q / 6 = outer g q a D (fun r => family g (flat D) 2 r) := by
  have he := carry_eq g hq (flat D) 2 a
  rw [flat_sum] at he
  norm_num [Nat.factorial] at he
  exact he

/-- The mean loss of the two chain mass. -/
theorem weak_pair_flat (hq : 0 ≤ q) (a : I) (D : Finset I) :
    outer g q a D (fun r => family g (flat D) 2 q - family g (flat D) 2 r) ≤
      2 * mag g q D * outer g q a D (fun r => mag g q D - mag g r D) := by
  have h := weak_pair g (flat_nonneg D) q a
  rw [spread_flat,variance_flat] at h
  have he : outer g q a D (fun r => family g (flat D) 2 q - family g (flat D) 2 r) =
      row g q a D * family g (flat D) 2 q - carry g (flat D) 2 a q / 6 := by
    rw [carry_two g hq]
    simp only [outer,row,Finset.sum_mul,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      rw [see_sub g hq a i continuous_const (continuous_family g (flat D) 2),see_const g hq]
  rw [he,erase_eq g hq]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
