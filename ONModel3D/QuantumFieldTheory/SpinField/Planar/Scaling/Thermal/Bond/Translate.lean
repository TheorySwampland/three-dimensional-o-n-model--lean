module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Reader
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! Translation through exactly one macroscopic unit. At reciprocal
integer spacing it agrees with the shift taking the near heat bond
to the far bond, also as an isometry on the two real L² spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

def fieldShift : Field 2 →L[ℝ] Field 2 := (Selection.Reference.translate (endSite 1)).precomp ℝ

def Invariant (Q : FieldLaw 2) : Prop :=
  MeasurePreserving fieldShift Q.toMeasure Q.toMeasure

def across (F : Test) : Test := F.compContinuous ⟨_, fieldShift.continuous⟩

variable {ν : State} {S : LatticeFamily} {z : Spacing → Spacing} {Q : FieldLaw 2}
    {n : ℕ} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}

theorem field_shift (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    (σ : SpinConfiguration 2) :
    let δ := reciprocal n hn
    fieldShift ((z δ).val • S δ σ) = (z δ).val • S δ (shift (endSite n) σ) := by
  let δ := reciprocal n hn
  have ht := ((lattice_scaled hS z) δ).2
  apply ContinuousLinearMap.ext
  intro g
  have hh := (Equiv.addLeft (endSite n)).hasSum_iff.mpr
    (ht σ (Selection.Reference.translate (endSite 1) g))
  refine (hh.congr_fun ?_).unique (ht (shift (endSite n) σ) g)
  intro x
  have he : (fun i => δ.val * ((endSite n + x) i : ℝ)) -
      (fun i => (endSite 1 i : ℝ)) = fun i => δ.val * (x i : ℝ) := by
    funext i
    by_cases hi : i = 1
    · simp [hi, endSite, mul_add, δ, reciprocal, (Nat.cast_pos.mpr hn : 0 < (n : ℝ)).ne']
    · simp [endSite, hi]
  simp only [Function.comp_apply, Equiv.coe_addLeft, Selection.Reference.translate,
    SchwartzMap.compSubConstCLM_apply, he, shift]

theorem shift_preserves (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    MeasurePreserving (shift x) ν.toMeasure ν.toMeasure :=
  (NonGaussian.Threshold.reflected hν).1.stationary x

theorem shift_law (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (z : Spacing → Spacing) (hn : 0 < n) :
    (law ν S z (reciprocal n hn)).map fieldShift = law ν S z (reciprocal n hn) := by
  let δ := reciprocal n hn
  let Y (σ : SpinConfiguration 2) := (z δ).val • S δ σ
  have hm : Measurable Y := ((lattice_scaled hS z) δ).1
  have he : fieldShift ∘ Y = Y ∘ shift (endSite n) := funext (field_shift hS z hn)
  have hh := shift_preserves hν (endSite n)
  change (ν.map Y).map fieldShift = ν.map Y
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map fieldShift.continuous.measurable hm, he,
    ← Measure.map_map hm hh.measurable, hh.map_eq]

theorem invariant (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hc : Tendsto (fun i => law ν S z (reciprocal (u i) (hup i))) atTop (𝓝 Q)) :
    Invariant Q := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hh : Q.map fieldShift = Q := tendsto_nhds_unique_of_eventuallyEq
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hc fieldShift.continuous) hc
    (Eventually.of_forall fun i => shift_law hν hS z (hup i))
  exact ⟨fieldShift.continuous.measurable, congrArg ProbabilityMeasure.toMeasure hh⟩

def motion (h : Invariant Q) : Magnetic Q →ₗᵢ[ℝ] Magnetic Q :=
  Lp.compMeasurePreservingₗᵢ ℝ fieldShift h

def moveBy (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) : Vector ν →ₗᵢ[ℝ] Vector ν :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (shift_preserves hν (endSite n))

theorem motion_probe (h : Invariant Q) (F : Test) :
    motion h (probe Q F) = probe Q (across F) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (probe Q F) h).trans ?_
  exact (MeasurePreserving.quasiMeasurePreserving h |>.ae_eq_comp
    (BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ F)).trans
    (BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ (across F)).symm

private theorem moveBy_continuous (hν : IsFreeBoundaryState betaChi ν)
    (F G : C(SpinConfiguration 2,ℝ)) (h : ∀ σ, F (shift (endSite n) σ) = G σ) :
    moveBy hν n (ContinuousMap.toLp 2 ν.toMeasure ℝ F) = ContinuousMap.toLp 2 ν.toMeasure ℝ G := by
  have hs := shift_preserves hν (endSite n)
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp 2 ν.toMeasure ℝ F) hs).trans ?_
  refine (hs.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν.toMeasure F)).trans ?_
  have he : F ∘ shift (endSite n) = ⇑G := funext h
  rw [he]
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) ν.toMeasure G).symm

theorem moveBy_near (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    moveBy hν n (near ν 1 n) = far ν 1 n := by
  simp only [near, far, direction, map_smul, index, one_mul, Nat.floor_natCast]
  exact congrArg _ (moveBy_continuous hν _ _ (wall_shift hν _ _))

theorem moveBy_read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (hn : 0 < n) (F : Test) :
    moveBy hν n (read ν hS f (reciprocal n hn) F) =
      read ν hS f (reciprocal n hn) (across F) :=
  moveBy_continuous hν _ _ fun σ => congrArg F (field_shift hS (probeUnit ν S f) hn σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
