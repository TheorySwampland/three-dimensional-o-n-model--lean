module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Positive.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Dipole

/-! The two dipoles use the normalization at their respective radii.
Changing the field unit cancels in the normalized covariance before the
spacing tends to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open scoped Topology

namespace Infrared

open Collision

theorem dipoleCov_map_smul (P : FieldLaw 2) (c : ℝ) (H A : Dipole) :
    dipoleCov (P.map (fun ω => c • ω)) H A = c ^ 4 * dipoleCov P H A := by
  simp only [dipoleCov, moment_map_smul, List.length_cons, List.length_nil,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring

/-- The two powers of the field unit in each two-point function cancel
the four powers in the centered numerator. -/
theorem covariance_map_smul (P : FieldLaw 2) {c : ℝ} (hc : c ≠ 0)
    (G : ℝ → ℝ) (H A : Dipole) (r s : ℝ) :
    covariance (P.map (fun ω => c • ω)) (fun t => c ^ 2 * G t) H A r s =
      covariance P G H A r s := by
  simp only [covariance, dipoleCov_map_smul, ← Finset.mul_sum]
  rw [show 48 * (c ^ 2 * G r) * (c ^ 2 * G s) = c ^ 4 * (48 * G r * G s) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 4 hc)]

theorem covariance_law (ν : ProbabilityMeasure (SpinConfiguration 2))
    {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing) (a : Spacing)
    (G : ℝ → ℝ) (H A : Dipole) (r s : ℝ) :
    covariance (law ν S z a) (fun t => (z a).val ^ 2 * G t) H A r s =
      covariance (ν.map (S a)) G H A r s := by
  have he : law ν S z a = (ν.map (S a)).map (fun ω => (z a).val • ω) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [law, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (continuous_const_smul _).measurable (hS a).1]
    rfl
  rw [he]
  exact covariance_map_smul _ (z a).property.ne' G H A r s

/-- Two separate limits of the denominators suffice at each fixed pair
of radii. Neither a uniform bound nor an exchange of scale limits is used. -/
theorem tendsto_covariance_of_tendsto {ι : Type} {l : Filter ι}
    {X : ι → FieldLaw 2} {P : FieldLaw 2} (h : HasFieldLimit l X P)
    {g : ι → ℝ → ℝ} {G : ℝ → ℝ} (H A : Dipole) {r s : ℝ}
    (hr : Tendsto (fun i => g i r) l (𝓝 (G r))) (hs : Tendsto (fun i => g i s) l (𝓝 (G s)))
    (hGr : G r ≠ 0) (hGs : G s ≠ 0) :
    Tendsto (fun i => covariance (X i) (g i) H A r s) l (𝓝 (covariance P G H A r s)) := by
  unfold covariance
  exact (tendsto_finsetSum _ fun γ _ => tendsto_dipoleCov h
    ((H.rotate γ).scale r) (A.scale s)).div ((hr.const_mul 48).mul hs)
      (mul_ne_zero (mul_ne_zero (by norm_num) hGr) hGs)

end Infrared

open Infrared (Dipole covariance)

/-- Transfer the covariance from raw lattice fields with moving
denominators to the heated probe limit. The lattice two-point functions
are multiplied by the square of the *critical* probe unit. -/
theorem HeatedLimit.tendsto_covariance {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ}
    {Q P : FieldLaw 2} (h : HeatedLimit ν S p T q u Q P) (hS : IsRawField S)
    {g : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (H A : Dipole) {r s : ℝ}
    (hr : Tendsto (fun i => (probeUnit ν S p (reciprocal (u i) (h.pos i))).val ^ 2 * g i r)
      atTop (𝓝 (G r)))
    (hs : Tendsto (fun i => (probeUnit ν S p (reciprocal (u i) (h.pos i))).val ^ 2 * g i s)
      atTop (𝓝 (G s)))
    (hGr : G r ≠ 0) (hGs : G s ≠ 0) :
    Tendsto (fun i => covariance
      ((XY.freeState (temperature betaChi T (u i) q)).map (S (reciprocal (u i) (h.pos i))))
      (g i) H A r s) atTop (𝓝 (covariance P G H A r s)) := by
  refine (Infrared.tendsto_covariance_of_tendsto h.heated
    (g := fun i t => (probeUnit ν S p (reciprocal (u i) (h.pos i))).val ^ 2 * g i t)
    (G := G) H A (r := r) (s := s) hr hs hGr hGs).congr fun i => ?_
  exact Infrared.covariance_law _ hS _ _ (g i) H A r s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
