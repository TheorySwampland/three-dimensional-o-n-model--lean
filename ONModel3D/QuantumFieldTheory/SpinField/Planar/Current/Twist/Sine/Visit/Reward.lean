module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Entry

/-! Remember the set of physical sites encountered in the first n
steps. A reward may depend on that set and on the true terminal field
leg. At the inspection horizon the uninspected continuation is still
summed exactly, including its endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

abbrev Reward (V : Type) := Finset V → V → ℝ

def read : ℕ → Reward V → Finset V → V → Reading V
  | 0, F, P, x => ∑ y, (F P y * (R.f y / 2)) • Imaginary.green R y x
  | n+1, F, P, x => (F (insert x P) x * (R.f x / 2)) • hold x R.vacuumMap +
      step R.base (read n F (insert x P)) x

def value (n : ℕ) (P : Finset V) (x : V) : Reward V →ₗ[ℝ] Reading V where
  toFun F := read R n F P x
  map_add' F G := by
    induction n generalizing P x with
    | zero =>
      simp only [read,Pi.add_apply,add_mul,add_smul,Finset.sum_add_distrib]
    | succ n ih =>
      have he (S : Finset V) : read R n (F+G) S = read R n F S + read R n G S :=
        funext fun y => ih S y
      rw [read,read,read,he,map_add,Pi.add_apply,Pi.add_apply,Pi.add_apply,add_mul,add_smul]
      abel
  map_smul' c F := by
    induction n generalizing P x with
    | zero =>
      simp only [read,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_smul,Finset.smul_sum,
        RingHom.id_apply]
    | succ n ih =>
      have he (S : Finset V) : read R n (c • F) S = c • read R n F S :=
        funext fun y => ih S y
      rw [read,read,he,map_smul,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
        mul_assoc,mul_smul,smul_add,RingHom.id_apply]

theorem value_zero (F : Reward V) (P : Finset V) (x : V) (q : V → ℝ) :
    value R 0 P x F q = ∑ y, F P y * Row.endpoint R x y q := by
  change read R 0 F P x q = _
  simp only [read,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Row.endpoint,mul_assoc]

theorem value_succ (n : ℕ) (F : Reward V) (P : Finset V) (x : V) (q : V → ℝ) :
    value R (n+1) P x F q = F (insert x P) x * (R.f x / 2) * hold x R.vacuumMap q +
      step R.base (fun y => value R n (insert x P) y F) x q := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
