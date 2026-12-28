module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth

/-!
# Making the panel amplitude independent of the lattice scale
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict

open Critical NonGaussian MeasureTheory ProbabilityTheory InformationTheory StatisticalMechanics
open Scaling.Equator.Window
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r t : ℕ}

def strength (M : ℝ) := Real.sqrt (M * (9 * slidingConstant))

variable {M : ℝ}

theorem strength_pos (hM : 0 < M) : 0 < strength M :=
  Real.sqrt_pos.mpr (mul_pos hM (mul_pos (by norm_num) slidingConstant_pos))

private theorem compare_sum (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r) :
    boxSum ν (2*(3*r)) ≤ 9 * slidingConstant * boxSum ν (2*r) := by
  have h := Threshold.boxSum_scale hν (m := 2*r) (n := 2*(3*r)) (by omega) (by omega)
  refine ((div_le_iff₀ (by positivity : (0:ℝ) < (↑(2*(3*r)) : ℝ)^2)).mp h).trans_eq ?_
  push_cast
  field_simp
  ring

private theorem ratio_sq (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hM : 0 < M) {w : ℝ} (hw : w ∈ Set.Icc 0 M) :
    (Real.sqrt (w / boxSum ν (2*r)) / amplitude ν (strength M) r)^2 ≤ 1 := by
  have hi := Threshold.boxSum_pos hν (2*r)
  have ho := Threshold.boxSum_pos hν (2*(3*r))
  have ha : 0 < amplitude ν (strength M) r :=
    div_pos (strength_pos hM) (Real.sqrt_pos.mpr ho)
  rw [div_pow, Real.sq_sqrt (div_nonneg hw.1 hi.le),
    div_le_iff₀ (sq_pos_of_pos ha), one_mul,
    amplitude, div_pow, strength, Real.sq_sqrt (mul_nonneg hM.le
      (mul_nonneg (by norm_num) slidingConstant_pos.le)),
    Real.sq_sqrt ho.le, div_le_div_iff₀ hi ho]
  refine (mul_le_mul hw.2 (compare_sum hν hr) ho.le hM.le).trans_eq ?_
  ring

def embed {Y : Ramp.Panel} (hs : Y.support ⊆ band r) : Coord Y ↪ Index r :=
  ⟨fun i => (⟨i.1.val, hs i.1.property⟩,i.2), by
    intro i j h
    exact Prod.ext (Subtype.ext (congrArg (fun x : ↥(band r) => x.val) (Prod.mk.inj h).1)) (Prod.mk.inj h).2⟩

theorem simulate (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hM : 0 < M) {Y : Ramp.Panel} (hY : Y.Fits (band r) M)
    {q : Gaussian.Table (Coord Y) → ℝ} (hq : Gap.Report.Test q 1) :
    ∃ q' : Gaussian.Table (Index r) → ℝ, Gap.Report.Test q' 1 ∧
      value ν (strength M) r q' = Gaussian.smooth q ∘ vector (boxSum ν (2*r)) Y := by
  let a : Coord Y → ℝ := fun i =>
    Real.sqrt (Y.weight i.1.val / boxSum ν (2*r)) / amplitude ν (strength M) r
  have ha : ∀ i, a i ^ 2 ≤ 1 := fun i => ratio_sq hν hr hM (hY.2 _ i.1.property)
  obtain ⟨q',hq',he⟩ := thin (embed hY.1) ha hq
  refine ⟨q',hq',?_⟩
  funext σ
  rw [value, Function.comp_apply, he, Function.comp_apply]
  refine congrArg (Gaussian.smooth q) ?_
  funext i
  have hp : 0 < amplitude ν (strength M) r :=
    div_pos (strength_pos hM) (Real.sqrt_pos.mpr (Threshold.boxSum_pos hν _))
  change (Real.sqrt (Y.weight i.1.val / boxSum ν (2*r)) / amplitude ν (strength M) r) *
      (amplitude ν (strength M) r * (σ i.1.val).val i.2) =
    Real.sqrt (Y.weight i.1.val / boxSum ν (2*r)) * (σ i.1.val).val i.2
  rw [← mul_assoc, div_mul_cancel₀ _ hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Predict
end
