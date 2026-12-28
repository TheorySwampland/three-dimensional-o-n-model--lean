module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Sign

/-! Reindexing unit signs as Boolean spins for the finite positive-association bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

open ConstructiveQFT.Model.Ising3D.ScalingLimit

def bits (s : V → Bool) : V → ℤˣ := fun i => Color.unitEquiv (s i)

def links (J : V → V → ℝ) (a : V → ℝ) (i j : V) := J i j * (a i * a j) / 2

omit [Fintype V] [DecidableEq V] in
theorem bits_val (s : V → Bool) (i : V) : ((bits s i : ℤ) : ℝ) = DSS.sgn (s i) := by
  rw [bits,Color.coe_unitEquiv]
  rfl

omit [DecidableEq V] in
theorem energy_bits (J : V → V → ℝ) (ℓ a : V → ℝ) (s : V → Bool) :
    energy J (signed (bits s) a) + ∑ i, ℓ i * signed (bits s) a i =
      DSS.hamiltonian (links J a) (ℓ*a) s := by
  rw [energy, DSS.hamiltonian,Finset.sum_div]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => ?_)
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [signed_mem, signed_mem,bits_val,bits_val,links]
    ring
  · rw [signed_mem,bits_val,Pi.mul_apply]
    ring

theorem sign_bits (J : V → V → ℝ) (ℓ a : V → ℝ) (P : (V → ℤˣ) → ℝ) :
    signMean J ℓ P a = DSS.average (links J a) (ℓ*a) (fun s => P (bits s)) := by
  have he (G : (V → ℤˣ) → ℝ) : (∑ u, G u * Real.exp (energy J (signed u a) +
      ∑ i, ℓ i * signed u a i)) =
        ∑ s, DSS.mass (links J a) (ℓ*a) s * G (bits s) := by
    symm
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) Color.unitEquiv) _ _ fun s => ?_
    change DSS.mass _ _ s * G (bits s) = G (bits s) * _
    rw [DSS.mass,← energy_bits,mul_comm]
    rfl
  rw [signMean,Mark.mass,signSum,signSum,div_div_div_cancel_right₀ (by positivity),he,he]
  simp only [DSS.average,DSS.part,mul_one]
  congr! 5

theorem covariance_bits (J : V → V → ℝ) (ℓ a : V → ℝ) (i j : V) :
    covariance J ℓ a i j = |Local.truncated (links J a) (ℓ*a) i j| := by
  simp only [covariance,sign_bits,bits_val,Local.truncated_eq_cov, Local.cov]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
