module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Scalar

/-!
# Bounds for the paths of single scores

All bounds are at fixed values of the parameter and of the report.
A single random variable dominates all scores and their first two
parameter derivatives.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


variable {H : Ω → ℝ} {d e : ℕ} {t : ℝ}

def Small (X H : Ω → ℝ) (d : ℕ) : Prop := ∀ ω, |X ω| ≤ H ω ^ d

structure PathBound (X : Path ν) (H : Ω → ℝ) (d : ℕ) (t : ℝ) : Prop where
  value : Small (X.val t) H d
  rate : Small (X.vel t) H d

structure CurveBound (X : Curve ν) (H : Ω → ℝ) (d : ℕ) (t : ℝ) : Prop where
  path : PathBound X.toPath H d t
  acceleration : Small (X.acc t) H d

variable {X Y : Ω → ℝ}

omit [MeasurableSpace Ω] in
theorem Small.mono (h : Small X H d) (hh : ∀ ω, 4 ≤ H ω) (he : d ≤ e) : Small X H e :=
  fun ω => (h ω).trans (pow_le_pow_right₀ (by linarith only [hh ω]) he)

omit [MeasurableSpace Ω] in
theorem Small.mul (h : Small X H d) (j : Small Y H e) : Small (fun ω => X ω * Y ω) H (d + e) := by
  intro ω
  rw [abs_mul, pow_add]
  exact mul_le_mul (h ω) (j ω) (abs_nonneg _) ((abs_nonneg _).trans (h ω))

omit [MeasurableSpace Ω] in
theorem Small.add (h : Small X H d) (j : Small Y H d)
    (hh : ∀ ω, 4 ≤ H ω) : Small (fun ω => X ω + Y ω) H (d + 1) := by
  intro ω
  refine (abs_add_le _ _).trans ((add_le_add (h ω) (j ω)).trans ?_)
  rw [pow_succ, ← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [hh ω]) ((abs_nonneg _).trans (h ω))

omit [MeasurableSpace Ω] in
theorem Small.quad {Z T : Ω → ℝ} (h : Small X H d) (j : Small Y H d)
    (k : Small Z H d) (l : Small T H d) (hh : ∀ ω, 4 ≤ H ω) :
    Small (fun ω => X ω + Y ω + (Z ω + T ω)) H (d + 1) := by
  intro ω
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
    (add_le_add (h ω) (j ω))) ((abs_add_le _ _).trans (add_le_add (k ω) (l ω)))).trans ?_)

  rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left (hh ω) ((abs_nonneg _).trans (h ω))]

theorem PathBound.mono {X : Path ν} (h : PathBound X H d t)
    (hh : ∀ ω, 4 ≤ H ω) (he : d ≤ e) : PathBound X H e t :=
  ⟨h.value.mono hh he, h.rate.mono hh he⟩

theorem PathBound.mul {X Y : Path ν} (h : PathBound X H d t) (j : PathBound Y H e t)
    (hh : ∀ ω, 4 ≤ H ω) : PathBound (X.mul Y) H (d + e + 1) t :=
  ⟨(h.value.mul j.value).mono hh (Nat.le_succ _),
    (h.rate.mul j.value).add (h.value.mul j.rate) hh⟩

theorem CurveBound.mono {X : Curve ν} (h : CurveBound X H d t)
    (hh : ∀ ω, 4 ≤ H ω) (he : d ≤ e) : CurveBound X H e t :=
  ⟨h.path.mono hh he, h.acceleration.mono hh he⟩

theorem CurveBound.mul {X Y : Curve ν} (h : CurveBound X H d t) (j : CurveBound Y H e t)
    (hh : ∀ ω, 4 ≤ H ω) : CurveBound (X.mul Y) H (d + e + 1) t :=
  ⟨h.path.mul j.path hh, (h.acceleration.mul j.path.value).quad
    (h.path.rate.mul j.path.rate) (h.path.rate.mul j.path.rate)
    (h.path.value.mul j.acceleration) hh⟩

theorem CurveBound.speed {X : Curve ν} (h : CurveBound X H d t) :
    PathBound X.speed H d t := ⟨h.path.rate, h.acceleration⟩

variable {I : Type} [Fintype I]

/-- A sixth moment of the common random envelope controls all
posterior products needed for the difference estimates. -/
structure Budget (S : I → Curve ν) (y : I → ℝ) (H : Ω → ℝ) (K t : ℝ) : Prop where
  large : ∀ ω, 4 ≤ H ω
  cost : 8 ≤ K
  score : PathBound (scorePath S y) H 1 t
  mean : ∀ Z, Small Z H 6 → |posterior ν (table S t) y Z| ≤ K

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
