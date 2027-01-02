module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Resolution

/-! Bound the change in the signed column under a change of the measured depth. The input direction is tested only on a fixed unit basis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Meet Network Selection.Path Selection.Path.Series
open Meet.Resolvent (Sequence)
open Lag.Panel (pullPrice pull_difference unit_input)
open WordJet PowerSeries
open scoped Classical Topology

variable {X I ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype I] [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))} (b : Module.Basis I ℝ X)
    {P Q : Family ℕ X (X →L[ℝ] (ι → ℝ))} {s n : ℕ} {t : ℤ} {x y : X} {A : ℝ}

theorem transport (hb : ∀ i, ‖b i‖ ≤ 1) (h₀ : ∀ s, R s 0 = 0) (ha : 0 ≤ A)
    (h : ∀ k ≤ n, ‖P (move t s) k - Q (move t s) k‖ ≤ A)
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (a : ι) :
    |column R P t s n (fun _ => x) y a - column R Q t s n (fun _ => x) y a| ≤
      pullPrice b (Lag.Ordinary.argument R s t) n * A := by
  let f (T : Family ℕ X (X →L[ℝ] (ι → ℝ))) (i : I) (z : X) :=
    PowerSeries.mk fun k => T (move t s) k (fun _ => z) (b i) a
  have he (T : Family ℕ X (X →L[ℝ] (ι → ℝ))) :
      column R T t s n (fun _ => x) y a =
        coeff n (Lag.pull b (Lag.Ordinary.argument R s t) (f T) x y) :=
    pull b h₀ (by intro i k z; unfold f; rw [coeff_mk])
  rw [he,he]
  refine pull_difference b _ ha ?_ hx hy
  intro i k hk z hz
  dsimp only [f]
  rw [coeff_mk,coeff_mk,← Real.norm_eq_abs]
  let L := P (move t s) k - Q (move t s) k
  refine (norm_le_pi_norm (L (fun _ => z) (b i)) a).trans ?_
  exact ((L (fun _ => z)).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hb i)).trans ((unit_input L hz).trans (h k hk)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
