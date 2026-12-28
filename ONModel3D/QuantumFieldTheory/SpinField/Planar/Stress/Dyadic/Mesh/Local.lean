module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The local mesh estimates on the measured polarizations

Both polarizations are sums of two entries with coefficients of
modulus at most one. In particular the free first moment estimate
passes to the prediction on every enclosing wall.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {h : ℕ → ℝ} {A C K q : ℝ} {n r k : ℕ}

private theorem probe_pair (U : Network) (h : ℕ → ℝ) (A : ℝ) (p : Part) (n : ℕ) :
    ∃ (i j a b : Fin 3) (x y : ℝ), |x| ≤ 1 ∧ |y| ≤ 1 ∧
      probe U h A p n =
        x • (fun σ => sample U h A n σ i j) + y • (fun σ => sample U h A n σ a b) := by
  cases p with
  | diagonal =>
    refine ⟨0, 0, 1, 1, 1, -1, by norm_num, by norm_num, ?_⟩
    funext σ
    simp [probe, contraction_diagonal_polarization, sub_eq_add_neg]
  | shear =>
    refine ⟨0, 1, 1, 0, 1/2, 1/2, by norm_num, by norm_num, ?_⟩
    funext σ
    simp only [probe, contraction_shear_polarization, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

variable {B : ℝ}

theorem Local.probe_measurable (hl : Local ν (sample U h A n) r B) (p : Part) :
    Measurable (probe U h A p n) := by
  obtain ⟨i, j, a, b, x, y, _, _, he⟩ := probe_pair U h A p n
  rw [he]
  exact ((hl.measurable i j).const_smul x).add ((hl.measurable a b).const_smul y)

theorem Local.probe_memLp (hl : Local ν (sample U h A n) r B) (p : Part) :
    MemLp (probe U h A p n) 2 ν.toMeasure := by
  obtain ⟨i, j, a, b, x, y, _, _, he⟩ := probe_pair U h A p n
  rw [he]
  exact ((hl.state i j).1.const_smul x).add ((hl.state a b).1.const_smul y)

theorem Local.probe_support (hl : Local ν (sample U h A n) r B) (p : Part) :
    DependsOn (probe U h A p n) (box r : Set Site) := by
  intro σ τ he
  exact congrArg (contraction (polarization p))
    (show sample U h A n σ = sample U h A n τ from Matrix.ext fun i j => hl.support i j he)

theorem Local.probe_free (hl : Local ν (sample U h A n) r B) (p : Part) (hk : r ≤ k) :
    Integrable (probe U h A p n) (freeCube k).toMeasure ∧
      (∫ σ, |probe U h A p n σ| ∂(freeCube k).toMeasure) ≤ 2 * B := by
  obtain ⟨i, j, a, b, x, y, hx, hy, he⟩ := probe_pair U h A p n
  let μ := (freeCube k).toMeasure
  let X := fun σ => sample U h A n σ i j
  let Y := fun σ => sample U h A n σ a b
  obtain ⟨hX, hX'⟩ := hl.free k hk i j
  obtain ⟨hY, hY'⟩ := hl.free k hk a b
  have hi : Integrable (x • X + y • Y) μ := (hX.smul x).add (hY.smul y)
  rw [he]
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ σ, |X σ| + |Y σ| ∂μ := by
      refine integral_mono hi.abs (hX.abs.add hY.abs) fun σ => ?_
      refine (abs_add_le (x * X σ) (y * Y σ)).trans ?_
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) hx)
        (mul_le_of_le_one_left (abs_nonneg _) hy)
    _ ≤ _ := by
      rw [integral_add hX.abs hY.abs, two_mul]
      exact add_le_add hX' hY'

theorem Local.probe_prediction (hl : Local ν (sample U h A n) r B) (p : Part)
    (hk : r ≤ k) (hk' : 0 < k) :
    prediction (probe U h A p n) k ≤ 2 * B := by
  obtain ⟨hi, he⟩ := hl.probe_free p hk
  exact (prediction_le_integral hk' (hl.probe_measurable p) hi).trans he

theorem Local.probe_integrable (hl : Local ν (sample U h A n) r B) (p : Part) :
    IntegrableProbe p (probe U h A p n) := by
  refine ⟨hl.probe_measurable p, ⟨r, hl.probe_support p⟩, ?_, hl.cubic.project p, ?_⟩
  · intro O σ τ he
    exact congrArg (contraction (polarization p)) (hl.invariant O σ τ he)
  · filter_upwards [eventually_ge_atTop r] with k hk using (hl.probe_free p hk).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
