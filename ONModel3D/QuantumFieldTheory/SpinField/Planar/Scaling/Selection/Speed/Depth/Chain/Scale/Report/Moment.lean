module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Clipping.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Posterior

/-! Strong distances on the two physical reports supply the
mixture moments of their common cube exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report

open Asymptotics Filter Reference
open Meet

def weight (a : ℕ → ℕ) (k n : ℕ) : ℝ := (1 + (n : ℝ)) ^ (a k)

theorem weight_one (a : ℕ → ℕ) (k n : ℕ) : 1 ≤ weight a k n :=
  one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg n))

theorem weight_slow (a : ℕ → ℕ) :
    ∀ k : ℕ, 2 ≤ k → ∃ D : ℕ, weight a k =O[atTop] (fun n => (n + 1 : ℝ) ^ D) := by
  intro k _
  refine ⟨a k, ?_⟩
  exact (isBigO_refl (weight a k) atTop).congr_right fun n => by
    rw [weight, add_comm (1 : ℝ) (n : ℝ)]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {l : Filter ℕ} {a' : ℕ → ℝ} {p q : ℕ → ℤ → Letters A}

theorem reports (a : ℕ → ℕ) (Q : ∀ s i, Reading.Sample B (q s i))
    (h : ∀ k : ℕ, 2 ≤ k → ∀ L > (0 : ℝ),
      Meet.Envelope l (fun n => L * Meet.window a' n) a'
        (fun n j => distance k (a k) (p n j) (q n j))) :
    Clipping.Reports l a' (Reading.reports Reading.cubes Q p) (weight a) := by
  intro L hL k hk
  refine ⟨fun n j => distance k (a k) (p n j) (q n j), h k hk L hL, ?_⟩
  exact Eventually.of_forall fun s j _ => ⟨distance_nonneg k (a k) (p s j) (q s j),
    fun n => moment_le (by omega) (a k) (p s j) (q s j) n⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report
end
