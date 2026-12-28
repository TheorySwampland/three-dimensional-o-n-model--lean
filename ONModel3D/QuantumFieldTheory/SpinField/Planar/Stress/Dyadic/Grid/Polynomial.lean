module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Plan

/-! # Uniform polynomial cost of a single centered root -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law}
    {r p : ℕ} {a B D M : ℝ}

def momentPrice (a B D : ℝ) (p : ℕ) : ℝ :=
  2 * scorePrice a B * 5 ^ 3 * D ^ 7 * (1 + powerPrice a B p + noiseMoment)

theorem momentPrice_pos (ha : 0 < a) (hB : 1 ≤ B) (hD : 0 < D) (p : ℕ) :
    0 < momentPrice a B D p := by
  have hs := scorePrice_pos ha hB
  have ht := powerPrice_nonneg ha hB p
  have hu := noiseMoment_nonneg
  unfold momentPrice
  positivity

theorem cost_poly (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hD : dimension I ≤ D * M ^ 3)
    (p : ℕ) :
    2 * cost a B M I (powerPrice a B p) ≤ momentPrice a B D p * M ^ 24 := by
  have hh := pow_le_pow_left₀ (dimension_pos I).le hD 7
  have hs := scorePrice_pos ha hB
  have ht := powerPrice_nonneg ha hB p
  have hu := noiseMoment_nonneg
  have h := mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 2 * scorePrice a B * M ^ 3 * 5 ^ 3 *
      (1 + powerPrice a B p + noiseMoment))
  unfold cost factor momentPrice
  exact le_trans (le_of_eq (by ring)) (le_trans h (le_of_eq (by ring)))

theorem Regular.centered_bound (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (hD : dimension I ≤ D * M ^ 3)
    (hp : 1 ≤ p) (hμ : Input ν r μ) (c : Part) :
    MemLp (centered ν (root ν M c T)) p μ.toMeasure ∧
      lpNorm (centered ν (root ν M c T)) p μ.toMeasure ≤ momentPrice a B D p * M ^ 24 := by
  obtain ⟨hr, he⟩ := hT.centered_lp ha hB hM hp hμ c
  exact ⟨hr, he.trans (cost_poly ha hB hM hD p)⟩

theorem Plan.Valid.centered_joint {P : Plan} (h : P.Valid ν M a B D r)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input ν r μ) (c : Part) :
    let f := fun x : P.Ω × SpinConfiguration 2 => centered ν (root ν M c (P.data x.1)) x.2
    MemLp f p (P.law.toMeasure.prod μ.toMeasure) ∧
      lpNorm f p (P.law.toMeasure.prod μ.toMeasure) ≤ momentPrice a B D p * M ^ 24 := by
  have hD : 0 < D := pos_of_mul_pos_left ((dimension_pos P.I).trans_le h.channels)
    (by positivity)
  have hC := momentPrice_pos ha hB hD p
  exact joint_moment (F := fun ω => centered ν (root ν M c (P.data ω))) hp (by positivity)
    (h.measurable.centered ν c)
    (fun ω => (h.regular ω).centered_bound ha hB hM h.channels hp hμ c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
