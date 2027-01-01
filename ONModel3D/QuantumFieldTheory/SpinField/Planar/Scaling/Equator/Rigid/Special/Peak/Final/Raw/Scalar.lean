module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Product
import Mathlib.Tactic.Positivity

/-! Finite-order scalar bounds along every list of unit directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Leibniz

open QFTInfra.Foundation (Point)
open scoped ContDiff

variable {x : Point 2} {f g : Point 2 → ℝ} {j n : ℕ}
    {ι : Type*} {S : Finset ι} {U V : ι → Point 2 → ℝ}

variable {A C : ℝ}

def Bounded (f : Point 2 → ℝ) (x : Point 2) (n : ℕ) (C : ℝ) :=
  ∀ j ≤ n, ∀ V : Fin j → Point 2, (∀ i, ‖V i‖ ≤ 1) →
    |iteratedFDeriv ℝ j f x V| ≤ C

theorem Bounded.nonneg (h : Bounded f x n C) : 0 ≤ C :=
  (abs_nonneg _).trans (h 0 (Nat.zero_le _) Fin.elim0 (fun i => Fin.elim0 i))

theorem Bounded.mul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (h : Bounded f x n A) (k : Bounded g x n C) (W : Fin n → Point 2)
    (hw : ∀ i, ‖W i‖ ≤ 1) :
    |iteratedFDeriv ℝ n (fun y => f y * g y) x W| ≤ 2^n*(A*C) := by
  let F := fun _ : Unit => f
  let G := fun _ : Unit => g
  have hs : Smooth {()} F := fun _ _ => hf
  have ht : Smooth {()} G := fun _ _ => hg
  have he : (fun y => f y * g y) = pairing {()} F G := by funext y; simp [pairing,F,G]
  rw [he]
  refine bound hs ht ?_ W hw
  intro j l hj X hX Y hY
  have hh : fixed {()} (fun i => iteratedFDeriv ℝ j (F i) x X) G =
      (iteratedFDeriv ℝ j f x X) • g := by
    funext y
    simp [fixed,F,G]
  rw [hh,iteratedFDeriv_const_smul_apply (contDiff_infty.mp hg l).contDiffAt]
  change |iteratedFDeriv ℝ j f x X * iteratedFDeriv ℝ l g x Y| ≤ _
  rw [abs_mul]
  exact mul_le_mul (h j (by omega) X hX) (k l (by omega) Y hY) (abs_nonneg _) h.nonneg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Leibniz
end
