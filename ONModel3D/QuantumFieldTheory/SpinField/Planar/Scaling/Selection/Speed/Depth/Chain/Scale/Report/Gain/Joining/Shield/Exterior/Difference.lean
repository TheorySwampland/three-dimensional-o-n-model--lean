module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Successor

/-! Transport the exterior observation in the presence of boundary interactions. The two generators act on opposite sides of the coefficient map and need not commute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset
open Precision.Shuffle (splitAt)
open scoped Classical

variable {E G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (D : ℕ → E →ₗ[ℝ] E) (L : ℕ → G →ₗ[ℝ] G)
    (A : G →ₗ[ℝ] E)

def evolves (D : ℕ → E →ₗ[ℝ] E) (x : ℕ → E) : Prop :=
  ∀ n, ((n+1:ℕ):ℝ) • x (n+1) = splitAt n fun i j => D i (x j)

def change : ℕ → G →ₗ[ℝ] E
  | 0 => A
  | n+1 => ((n+1:ℕ):ℝ)⁻¹ •
      ∑ i ∈ range (n+1), ((D i).comp (change (n-i)) - (change (n-i)).comp (L i))
termination_by n => n
decreasing_by omega

theorem change_step (n : ℕ) (x : G) :
    ((n+1:ℕ):ℝ) • change D L A (n+1) x =
      splitAt n (fun i j => D i (change D L A j x)) -
        splitAt n (fun i j => change D L A i (L j x)) := by
  rw [change,LinearMap.smul_apply,smul_inv_smul₀ (Nat.cast_pos.mpr (Nat.succ_pos n)).ne',
    ← Precision.Shuffle.flip n (fun i j => change D L A i (L j x))]
  simp only [splitAt,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.comp_apply,sum_sub_distrib]

theorem change_one (x : G) : change D L A 1 x = D 0 (A x) - A (L 0 x) := by
  simp [change]

theorem constant (he : ∀ i x, D i (A x) = A (L i x)) (n : ℕ) (hn : 0 < n) :
    change D L A n = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact (Nat.lt_irrefl _ hn).elim
    | succ n =>
      rw [change]
      refine (congrArg (_ • ·) (sum_eq_zero (fun i _ => ?_))).trans (smul_zero _)
      by_cases hi : n-i = 0
      · rw [hi,change,sub_eq_zero]
        exact LinearMap.ext (he i)
      rw [ih (n-i) (by omega) (by omega),LinearMap.comp_zero,LinearMap.zero_comp,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
