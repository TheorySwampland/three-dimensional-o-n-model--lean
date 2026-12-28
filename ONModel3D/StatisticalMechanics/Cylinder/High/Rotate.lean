module

public import ONModel3D.StatisticalMechanics.Cylinder.High.Repeat
import Mathlib.Tactic

/-! Cyclically permuting the periods preserves the partition. This puts each doubling in time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N L b d : ℕ+} {β ρ m δ h ε : ℝ}

open Stiffness.Markov (spins)
open LeeYang (partition prior)
open FixedCenter.Large.Cylinder (power square Hermitian)

variable {r : ℕ}

def rotate (L b d : ℕ+) : Torus L b d ≃ Torus d L b where
  toFun z := (z.2.2, z.1, z.2.1)
  invFun z := (z.2.1, z.2.2, z.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem energy_rotate (β h : ℝ) (σ : Torus d L b → Spin N) :
    energy N L b d β h (σ ∘ rotate L b d) = energy N d L b β h σ := by
  rw [energy_eq, energy_eq]
  refine Fintype.sum_equiv (rotate L b d) _ _ ?_
  rintro ⟨x,y,z⟩
  simp only [Function.comp_apply, rotate, Equiv.coe_fn_mk, Prod.mk_add_mk]
  ring

theorem rotate_Z (N L b d : ℕ+) (β h : ℝ) : Z N L b d β h = Z N d L b β h := by
  apply Complex.ofReal_injective
  unfold Z LeeYang.partition
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  have he := FixedCenter.Large.Cylinder.integral_reindex (rotate L b d)
    (fun σ => (Real.exp (energy N L b d β h σ) : ℂ))
  simpa only [energy_rotate] using he.symm

theorem double (N b d : ℕ+) (β h : ℝ) (hL : Even L.val) :
    |Real.log (Z N (2*L) b d β h) - 2 * Real.log (Z N L b d β h)| ≤
      2 * I N L b d β h := by
  simpa only [Nat.cast_ofNat] using
    repeat_bound N b d β h hL (by decide : 0 < 2) (M := 2*L) (by simp)

theorem three (N : ℕ+) (β h : ℝ) (hL : Even L.val) :
    |Real.log (Z N (2*L) (2*L) (2*L) β h) - 8 * Real.log (Z N L L L β h)| ≤
      2 * I N L (2*L) (2*L) β h + 4 * I N L (2*L) L β h + 8 * I N L L L β h := by
  have h₁ := double N L L β h hL
  have h₂ := double N (2*L) L β h hL
  have h₃ := double N (2*L) (2*L) β h hL
  rw [← rotate_Z N (2*L) L L] at h₂
  rw [← rotate_Z N (2*L) (2*L) L] at h₃
  rw [abs_le] at *
  constructor <;> linarith only [h₁, h₂, h₃]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.High
end
