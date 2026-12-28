module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Mirror.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.HarmonicReflection
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Gram
import MaximalCorrelation.Covariance

/-! The Newton covariance makes a reflected Laplace insertion null.
The two-word positivity argument takes place in the limiting field, so
the state is free to change with the lattice spacing. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical MeasureTheory OrderedPhase OrderedPhase.Wick QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

variable {D : ℝ} {P : FieldLaw 2}

private theorem pair_null (hm : MomentData P) {w : Normal} {a b : Word 2}
    (ha : a.Positive w) (hb : b.Positive w) (hz : wordPair P a (a.flip w) = 0) :
    wordPair P (a.flip w) b = 0 := by
  have hsq : wordPair P (a.flip w) b ^ 2 ≤ wordPair P a (a.flip w) * wordPair P b (b.flip w) := by
    refine sq_le_of_quadratic fun t => ?_
    have hp := hm.positive w (Fin 2) ![t, 1] ![a,b] (fun i => by
      fin_cases i
      · exact ha
      · exact hb)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one,
      ← hm.symmetry w a b, wordPair_comm P b (a.flip w)] at hp
    linarith only [hp]
  rw [hz, zero_mul] at hsq
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- A Laplace insertion on the negative side vanishes against every
compact polynomial word on the positive side. -/
theorem InWindow.harmonic (h : InWindow D P) (hn : Newton P) (v : SpinSpace 2)
    {n : ℕ} (f : RealTest) (g : Fin n → SpinTest 2)
    (hf : HasCompactSupport (⇑f)) (hg : ∀ j, HasCompactSupport (⇑(g j)))
    (hF : ∀ x : Point 2, 0 ≤ x 0 → f x = 0)
    (hG : ∀ j (x : Point 2), x 0 ≤ 0 → g j x = 0) :
    (∫ ω, ω (directionTest v (negativeLaplace f)) * (∏ j, ω (g j)) ∂P.toMeasure) = 0 := by
  obtain ⟨c, _, hc⟩ := hn
  let w := Normal.axis 0
  let u := scalarFlip 0 f
  let F := directionTest v (negativeLaplace u)
  let a : Word 2 := ⟨1, fun _ => F⟩
  let b : Word 2 := ⟨n, g⟩
  have h₁ : HasCompactSupport (⇑u) := hasCompactSupport_scalarFlip _ hf
  have h₂ (x : Point 2) (hx : x 0 ≤ 0) : u x = 0 :=
    hF (planeFlip 0 x) (by simpa [planeFlip_apply] using hx)
  have ha : a.Positive w := by
    refine ⟨fun _ => hasCompactSupport_directionTest _ (hasCompactSupport_negativeLaplace h₁),
      fun _ x hx => ?_⟩
    change directionTest v (negativeLaplace u) x = 0
    rw [directionTest_apply, negativeLaplace_zero_of_nonpos 0 u h₂ _ hx, zero_smul]
  have hb : b.Positive w := ⟨hg, hG⟩
  have hnull := integral_reflected_laplace_zero (μ := P) 0 v (‖v‖ ^ 2 * c)
    (fun x y hx hy => by
      rw [h.pair_direction, hc x y hx hy, ← mul_assoc]
      rfl) u h₁ h₂
  have he : vectorFlip 0 F = directionTest v (negativeLaplace (scalarFlip 0 u)) := by
    rw [show F = directionTest v (negativeLaplace u) from rfl,
      vectorFlip_directionTest, scalarFlip_negativeLaplace]
  have he' (ω : Field 2) : (a.flip w).read ω = ω (directionTest v (negativeLaplace (scalarFlip 0 u))) := by
    change (∏ _i : Fin 1, ω (vectorFlip 0 F)) = _
    rw [Fin.prod_const, pow_one, he]
  have hzero : wordPair P a (a.flip w) = 0 := by
    simp only [wordPair, he']
    simpa only [a, Word.read, Fin.prod_const, pow_one, F] using! hnull
  have hout := pair_null h.momentData ha hb hzero
  simp only [wordPair, he', u, scalarFlip_involutive 0 f] at hout
  exact hout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
