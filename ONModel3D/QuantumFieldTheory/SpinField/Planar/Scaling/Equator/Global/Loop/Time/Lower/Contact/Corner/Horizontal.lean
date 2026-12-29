module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Carried
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Transfer
import Mathlib.Tactic.FinCases

/-! Extend the lattice readings into the spectral tube of the horizontal cut. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner

open MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane.Sheet.Mirror
open Recovery.Plane.Sheet.Mirror.Time (Tested translate)
open Light.Frequency (displacedSample)
open Light.Plane (Whole step)

private theorem shifted_reading (G : SpinConfiguration 2 → ℂ)
    (i j : ℕ) (l : ℤ) (σ : SpinConfiguration 2) :
    translate (-2*l) G (shift (along i j) σ) =
      G (shift (fun k => (Pi.single 0 ((2*i : ℕ) : ℤ) + tangent j l : Site)
        (Equiv.swap (0 : Fin 3) 1 k)) σ) := by
  have he : along i j + Pi.single 0 (-2*l) =
      fun k => (Pi.single 0 ((2*i : ℕ) : ℤ) + tangent j l : Site) (Equiv.swap (0 : Fin 3) 1 k) := by
    funext k
    fin_cases k <;> simp [tangent, Equiv.swap_apply_def, Nat.cast_mul]
  apply congrArg G
  funext x
  change σ (along i j + (Pi.single 0 (-2*l) + x)) =
    σ ((fun k => (Pi.single 0 ((2*i : ℕ) : ℤ) + tangent j l : Site)
      (Equiv.swap (0 : Fin 3) 1 k)) + x)
  rw [← add_assoc, he]

theorem horizontal {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {a p η : ℝ} {N : ℕ} {m n : ℤ} (h : Full hν p η) (hη : 0 < η)
    (hN : 0 < N) (hmn : m ≤ n) (hk : 2*a*(N : ℝ) ≤ ((n-m).toNat : ℝ)) (b : ℝ)
    {x y : Whole ν} (hx : Word.Prepared hν false (0 : Fin 2).succ m x)
    (hy : Word.Prepared hν false (0 : Fin 2).succ m y)
    {P Q : Whole ν →L[ℂ] Whole ν}
    (pP : Tested hν true (0 : Fin 2).succ n P) (q : Tested hν false (0 : Fin 2).succ m Q) :
    ∃ F : Triple → ℂ, Tube p F ∧ ∀ (i j : ℕ) (l : ℤ), l ≠ 0 → l.natAbs < N →
      ‖F (node a b N i j l) - displacedSample (step hν) (carried hν P i j) Q x y N l‖ ≤
        Real.exp (-(2*a*η)*(N : ℝ)) := by
  obtain ⟨F, G, hFb, hGb, hF, hG, hFr, hGr, hmove⟩ := moving hν hN hx hy pP q
  obtain ⟨x', y', hx', hy', haxial⟩ := axial hν hmn hF hG hFb hGb hFr hGr
  obtain ⟨f, hf, he⟩ := extend hν h hη hN hk b hx' hy'
  refine ⟨f, hf, fun i j l hl hlN => ?_⟩
  have hread : displacedSample (step hν) (carried hν P i j) Q x y N l =
      ∫ σ, F σ * translate (-2*l) G (shift (along i j) σ) ∂ν.toMeasure :=
    hmove (along i j) (along_zero i j) l hl hlN
  rw [hread]
  have hreading := integral_congr_ae (μ := ν.toMeasure)
    (.of_forall fun σ => congrArg (F σ * ·) (shifted_reading G i j l σ))
  rw [hreading, haxial (2*i) (tangent j l) (tangent_zero j l)]
  exact he i j l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Corner
end
