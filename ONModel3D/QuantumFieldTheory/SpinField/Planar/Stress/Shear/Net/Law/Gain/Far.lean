module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single.Deduced

/-!
# Near and far estimates at fixed physical radii

Use two copies of the original lattice mesh, both with spacing ℓ and
shared cutoff width Mℓ. Each copy then has depth M. The single-grid
variation estimate uses the unchanged height field on the two nested
tables and works for every phase and orthogonal frame.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain

open MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Fixed.Construction Fixed.Construction.Mesh

variable {ν : Grid.Law} {W : Grid.Window} {k : ℕ} {d ℓ₀ ℓ L M E a D q : ℝ}

/-- The physical depth M is realized exactly. The offset, orientation
and all retained noise coordinates agree between the two tables. -/
theorem pair_at_sector (hk : 4 ≤ (k:ℝ))
    (hsec : Root.Nets.SectorAt ν W k d ℓ₀ M E)
    (hℓ : ℓ₀ ≤ ℓ) (hw : 4 * (k:ℝ) ≤ ℓ)
    (hL : 65536 ≤ L) (hle : L ≤ M) (hM : M ≤ 2*L) :
    ∀ (x : Point 2) (g : SpinGroup 3) (n : ℕ), n = 2 ∨ n = 3 →
      Root.Trim.MeanClose Height.law.toMeasure
        (fun η => Grid.Net.table W ν (Grid.heights k d) k ℓ M (x,g,η))
        (fun η => Grid.Net.table W ν (Grid.heights k d) k ℓ L (x,g,η))
        (Grid.Net.includeIndex k hle) ν L n E ∧
      Root.Trim.MeanTail Height.law.toMeasure
        (fun η => Grid.Net.table W ν (Grid.heights k d) k ℓ M (x,g,η))
        ν M L n E := by
  have hp : 0 < ℓ := by linarith
  let N : Root.Nets := {
    k := k
    hk := hk
    D := d
    length := fun _ => ℓ
    wide := fun _ => hw
    width := M * ℓ
    covers := fun _ => le_mul_of_one_le_left hp.le (by linarith) }
  have hd : N.depth false = M := mul_div_cancel_right₀ M hp.ne'
  have hb : N.SingleBudget W ν false L E :=
    N.single_at W (M := M) hsec hℓ hL (by rwa [hd])
      (by rw [hd]; linarith) (by linarith) (by linarith)
  unfold Root.Nets.SingleBudget at hb
  rw [hd] at hb
  exact hb.choose_spec

/-- The lower threshold for the mesh spacing is independent of the two
physical radii. Only their common lower bound is needed at this step. -/
theorem pair_of_sector (hk : 4 ≤ (k:ℝ))
    (hsec : Root.Nets.SectorBound ν W k d a D q) :
    ∃ L₀ : ℝ, ∀ L M : ℝ, L₀ ≤ L → ∀ hle : L ≤ M, M ≤ 2*L →
      ∀ᶠ ℓ : ℕ in atTop, ∀ (x : Point 2) (g : SpinGroup 3) (n : ℕ), n = 2 ∨ n = 3 →
        Root.Trim.MeanClose Height.law.toMeasure
          (fun η => Grid.Net.table W ν (Grid.heights k d) k ℓ M (x,g,η))
          (fun η => Grid.Net.table W ν (Grid.heights k d) k ℓ L (x,g,η))
          (Grid.Net.includeIndex k hle) ν L n (D * M ^ q * Real.exp (-(a * M))) ∧
        Root.Trim.MeanTail Height.law.toMeasure
          (fun η => Grid.Net.table W ν (Grid.heights k d) k ℓ M (x,g,η))
          ν M L n (D * M ^ q * Real.exp (-(a * M))) := by
  obtain ⟨s,R,hs⟩ := hsec
  refine ⟨max 65536 R, ?_⟩
  intro L M hL hle hM
  have ht : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop s, ht.eventually_ge_atTop (4 * k)] with ℓ hℓ hw
  exact pair_at_sector hk (hs M ((le_max_right _ _).trans (hL.trans hle))) hℓ hw
    ((le_max_left _ _).trans hL) hle hM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain
end
