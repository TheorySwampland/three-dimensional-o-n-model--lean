module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Newton.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.HarmonicReflection
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Gram
import MaximalCorrelation.Covariance

/-!
# Scalar Newton exclusion for pinned blocks

Only the limiting scalar moment data are used. The reflected Laplacian
has zero norm and gives the harmonic condition of the Wick recursion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open Critical OrderedPhase MeasureTheory Filter QFTInfra.Foundation
open scoped Topology

open Wick
open QFTInfra.LatticeMaximalCorrelation (sq_le_of_quadratic)

namespace Newton

theorem null_word {N : ℕ+} {P : FieldLaw N} (hm : MomentData P)
    {w : Normal} {a b : Word N} (ha : a.Positive w) (hb : b.Positive w)
    (hz : wordPair P a (a.flip w) = 0) : wordPair P (a.flip w) b = 0 := by
  have hi : wordPair P (a.flip w) b ^ 2 ≤ wordPair P a (a.flip w) * wordPair P b (b.flip w) := by
    apply sq_le_of_quadratic
    intro t
    have h := hm.positive w (Fin 2) ![t, 1] ![a, b] (by
      intro i
      fin_cases i
      · exact ha
      · exact hb)
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one,
      ← hm.symmetry w a b, wordPair_comm P b (a.flip w)] at h
    linarith only [h]
  rw [hz, zero_mul] at hi
  exact sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _))

variable {P : FieldLaw 1} {c : ℝ}

/-- Normalization of the scalar covariance, including the factor 4π. -/
def PairLaw (P : FieldLaw 1) (c : ℝ) : Prop :=
  ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂P.toMeasure) = c * newtonPair f g

private theorem scalar_direction (v : SpinSpace 1) (f : RealTest) :
    directionTest v f = v 0 • componentTest 0 f := by
  apply SchwartzMap.ext
  intro x
  rw [directionTest_apply, smul_apply, componentTest_apply, smul_comm (v 0)]
  congr 1
  ext i
  have hi : i = 0 := Fin.eq_zero (show Fin 1 from i)
  change v i = v 0 * (EuclideanSpace.single 0 (1 : ℝ) : SpinSpace 1) i
  rw [hi, EuclideanSpace.single, PiLp.single_eq_same, mul_one]

theorem PairLaw.direction (hc : PairLaw P c) (v : SpinSpace 1)
    (f g : RealTest) (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    (∫ ω, ω (directionTest v f) * ω (directionTest v g) ∂P.toMeasure) =
      (v 0 ^ 2 * c) * newtonPair f g := by
  simp only [scalar_direction v, map_smul, smul_eq_mul]
  simp_rw [mul_mul_mul_comm (v 0) _ (v 0)]
  rw [integral_const_mul, hc _ _ hf hg, sq]
  ring

theorem PairLaw.harmonic (hc : PairLaw P c) (hm : MomentData P)
    (v : SpinSpace 1) {n : ℕ} (f : RealTest) (g : Fin n → SpinTest 1)
    (hf : HasCompactSupport ⇑f) (hg : ∀ j, HasCompactSupport ⇑(g j))
    (hF : ∀ x : Point 2, 0 ≤ x 0 → f x = 0)
    (hG : ∀ j (x : Point 2), x 0 ≤ 0 → g j x = 0) :
    (∫ ω, ω (directionTest v (negativeLaplace f)) * (∏ j, ω (g j)) ∂P.toMeasure) = 0 := by
  let u := scalarFlip 0 f
  let a : Word 1 := ⟨1, fun _ => directionTest v (negativeLaplace u)⟩
  let b : Word 1 := ⟨n, g⟩
  have hu : HasCompactSupport ⇑u := hasCompactSupport_scalarFlip _ hf
  have hU (x : Point 2) (hx : x 0 ≤ 0) : u x = 0 :=
    hF (planeFlip 0 x) (by simpa [planeFlip_apply] using hx)
  have ha : a.Positive (.axis 0) := by
    refine ⟨fun _ => hasCompactSupport_directionTest _ (hasCompactSupport_negativeLaplace hu),
      fun _ x hx => ?_⟩
    change directionTest v (negativeLaplace u) x = 0
    rw [directionTest_apply, negativeLaplace_zero_of_nonpos 0 u hU _ hx, zero_smul]
  have hb : b.Positive (.axis 0) := ⟨hg, hG⟩
  have hu₀ := integral_reflected_laplace_zero (μ := P) 0 v (v 0 ^ 2 * c)
    (hc.direction v) u hu hU
  have he (ω : Field 1) :
      (a.flip (.axis 0)).read ω = ω (directionTest v (negativeLaplace (scalarFlip 0 u))) := by
    change (∏ _i : Fin 1, ω (vectorFlip 0 (directionTest v (negativeLaplace u)))) = _
    rw [Fin.prod_const, pow_one, vectorFlip_directionTest, scalarFlip_negativeLaplace]
  have hz : wordPair P a (a.flip (.axis 0)) = 0 := by
    simp only [wordPair, he]
    simpa only [a, Word.read, Fin.prod_const, pow_one] using! hu₀
  have ht := null_word hm ha hb hz
  simp only [wordPair, he, u, scalarFlip_involutive 0 f] at ht
  exact ht

/-- Vanishing of the Newton coefficient follows from one pair of separated
positive windows. The normalization need not be known in advance. -/
theorem PairLaw.zero (hc : PairLaw P c) (h₀ : 0 ≤ c) (ht : SeparatedTilts P)
    (hm : MomentData P) (hcl : ∀ {n m : ℕ} (f : Fin n → SpinTest 1) (g : Fin m → SpinTest 1),
      (∀ i, HasCompactSupport ⇑(f i)) → (∀ j, HasCompactSupport ⇑(g j)) →
      Tendsto (fun u : Point 2 => mixedMoment P
        (Fin.append f (fun j => spatialShift (-u) (g j)))) (cocompact (Point 2))
          (𝓝 (mixedMoment P f * mixedMoment P g)))
    (hz : ∀ f : SpinTest 1, (∫ ω, ω f ∂P.toMeasure) = 0)
    (hl : HasLocalMoment P) : c = 0 := by
  have hw : Realized P := ⟨hm, fun v _ f g => hc.harmonic hm v f g, hcl, hz, hl⟩
  obtain ⟨f, g, hf, hg, hp, hb⟩ := exists_tests ht
  have hn := covariance_nonpos hw hb
  rw [hc _ _ hf hg] at hn
  exact le_antisymm (nonpos_of_mul_nonpos_left hn hp) h₀

end Newton

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
