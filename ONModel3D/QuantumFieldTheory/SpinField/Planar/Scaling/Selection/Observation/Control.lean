module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! Compactness along vanishing sequences bounds an individual observation
uniformly on the fine meshes. Probe comparison then bounds the coefficient
of the reference subtraction in the box unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

/-- Field in the box unit at the given real time. -/
def boxLaw (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (t : ℝ) : FieldLaw 2 :=
  law ν S (varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg) (spacing t)

theorem bounded_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ s in atTop,
      |Separate.read i (law ν S (probeUnit ν S p) (spacing s))| ≤ B := by
  by_contra h
  have hb (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧
      (n : ℝ) < |Separate.read i (law ν S (probeUnit ν S p) (spacing t))| := by
    by_contra! hn
    exact h ⟨n, Nat.cast_nonneg _, eventually_atTop.mpr ⟨n, hn⟩⟩
  choose s hs he using hb
  have ht : Tendsto s atTop atTop := tendsto_atTop_mono hs tendsto_natCast_atTop_atTop
  have hv : Vanishing (spacing ∘ s) := Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  obtain ⟨k, μ, hk, hl, _⟩ := probe_extract hν hS hp hv
  have hh := (Separate.sync hl i).abs.eventually_lt_const (lt_add_one _)
  have hu : Tendsto (fun j => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  obtain ⟨j, hj, hkj⟩ := (hh.and (hu.eventually_ge_atTop (|Separate.read i μ| + 1))).exists
  exact (he (k j)).not_ge (hj.le.trans hkj)

theorem bounded_coefficient (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in atTop,
      |i.n * Separate.read i (boxLaw hν S t) / (2 * variance (boxLaw hν S t) p)| ≤ B := by
  obtain ⟨K, hK, hk⟩ := bounded_read hν hS hp i
  obtain ⟨L, U, hL, hU, hc⟩ := probe_comparable hν hS hp
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  refine ⟨i.n * (U ^ i.n * K) / (2 * L ^ 2), by positivity, ?_⟩
  filter_upwards [hk, tendsto_spacing.eventually hc, eventually_pos hν hS hp] with t ht hc' ht'
  let c := (z (spacing t)).val * probeNorm ν S p (spacing t)
  have hpos : 0 < c := mul_pos (z (spacing t)).property ht'
  have he : Separate.read i (boxLaw hν S t) =
      c ^ i.n * Separate.read i (law ν S (probeUnit ν S p) (spacing t)) := by
    rw [boxLaw, law_change_probe ν hS z ht', Separate.read, FirstZero.Ball.RealWord,
      mixedMoment_map_smul]
    rfl
  have hv : variance (boxLaw hν S t) p = c ^ 2 := variance_law ν hS z p _
  rw [he, hv, abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg i.n),
    abs_of_pos (pow_pos hpos _),
    abs_of_pos (by positivity : 0 < 2 * c ^ 2)]
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ hpos.le hc'.2 _) ht (abs_nonneg _) (by positivity))
      (Nat.cast_nonneg _)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hc'.1 _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation
end
