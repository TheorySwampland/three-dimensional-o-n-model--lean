module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Step.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Transfer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Price a transition certified by a joint source and a paired draw at the uniform exponential rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Finset Reference Reflect
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Reflect.Trial (Admissible payment payment_mono payment_add payment_sum payment_sum_le)
open scoped Classical
open Real (exp)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

private theorem count_le {r R b : ℕ} {A : ℝ} (hr : r ≤ 8*(2*b*R))
    (hA : (32*(b:ℝ)+1)^3 ≤ A) : ((box r).card:ℝ) ≤ A*(1+(R:ℝ))^3 := by
  rw [box_card]
  push_cast
  have he : (r:ℝ) ≤ 8*(2*(b:ℝ)*R) := by exact_mod_cast hr
  have hb : 2*(r:ℝ)+1 ≤ (32*b+1)*(1+(R:ℝ)) := by
    linarith only [he,Nat.cast_nonneg (α := ℝ) b,Nat.cast_nonneg (α := ℝ) R]
  refine (pow_le_pow_left₀ (by positivity) hb 3).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hA (by positivity)

variable {Ω Θ U V : Type} [Fintype Ω] [Fintype Θ]
    [Nonempty U] [Fintype U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V] {R' R L' L M' M : ℕ}
    {J : Joint Ω Θ U V R' R} {T : Θ → Pairing V Ω R} {p : Letters U} {q : Letters V}
    {F : ∀ s, Word U s → ℝ} {G : ∀ s, Word V s → ℝ} {a C ε H E : ℝ}

variable [MeasurableSingletonClass U] [MeasurableSingletonClass V] {A c η : ℝ} {b : ℕ}

/-- The exact single-step premise of transfer. The constants A and c
are chosen before the two boxes, record space and phase space. -/
theorem from_joint {J : Joint Ω Θ U V (2*b*R) R}
    (hb : Radius b L' L) (hL : 16 ≤ L) (hM : 3 ≤ M) (hm : M' ≤ M) (hr : M*L^4 ≤ R)
    (hA : (32*(b:ℝ)+1)^3 ≤ A) (hc : 0 < c)
    (hp : Homogeneous p) (hq : Homogeneous q) (hq' : ∀ S x, 0 < entries q S x)
    (hJ : J.Exact p q) (hP : J.Projected q G L a C ε) (ha : J.Aligned T L M)
    (hT : J.Draw T p q F L' L M' M H E)
    (hC : C ∈ Set.Icc 0 (A*(1+(R:ℝ))^3))
    (hε : ε ∈ Set.Icc 0 (A*(1+(R:ℝ))^3*exp (-(c*L))))
    (hH : H ∈ Set.Icc 0 (A*(1+(R:ℝ))^3))
    (hE : E ∈ Set.Icc 0 (A*(1+(R:ℝ))^3*exp (-(c*L))))
    (he : Large p F L' M' (2*b*R) η) :
    Large q G L M R (2*η + 21*A^3*(1+(R:ℝ))^9*exp (-(c/2*L))) := by
  have hroom (l r : ℕ) (hl : 1 ≤ l) (hr : M*l^4 ≤ r) :
      3*l ≤ M*l^4 ∧ 3*r+2*l+M*l^4 ≤ 8*r := by
    have hu := Nat.mul_le_mul hM (le_self_pow₀ hl (by decide : 4 ≠ 0))
    omega
  have h₀ := hroom L R (by omega) hr
  have h₁ := hroom L' _ (by have := hb.length; omega) (hb.fits hr)
  have hw := Nat.mul_le_mul_right (L'^4) hm
  have s : Stage J T p F q G L' L M' M a C ε H E :=
    ⟨hJ,hP,ha,hT,hp,hq,hq',h₀.2,by omega,h₀.1,hE.1⟩
  have hN : 1 ≤ A*(1+(R:ℝ))^3 :=
    one_le_mul_of_one_le_of_one_le
      ((one_le_pow₀ (le_add_of_nonneg_left (by positivity))).trans hA)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hR : R ≤ 2*b*R := le_mul_of_one_le_left (Nat.zero_le _) (by have := hb.positive; omega)
  have hf := count_le (show 3*(2*b*R)+2*L' ≤ 8*(2*b*R) by omega) hA
  have hg := count_le (show 3*R+2*L ≤ 8*(2*b*R) by omega) hA
  apply Strong.mono (s.large (Real.exp_pos (c*L/2)) hH.1 he)
  refine add_le_add le_rfl ?_
  refine (expense_bound hN (by positivity : 0 ≤ c*(L:ℝ)) (by positivity) (by positivity)
    hC.1 hε.1 hE.1 hf hg hC.2 hε.2 hH.2 hE.2).trans_eq ?_
  rw [show c*(L:ℝ)/2 = c/2*L by ring]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
