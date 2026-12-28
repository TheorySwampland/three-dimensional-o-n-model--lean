module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Renormalized
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Spectral.ProbeProfile

/-! The one-component spectrum has half the mass of the full spin
spectrum. The reverse Fejér estimate bounds the rescaled profile at
frequency one independently of the row and of the lattice spacing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open OrderedPhase OrderedPhase.Spectral OrderedPhase.Flat
open NonGaussian (betaChi)
open scoped Topology

abbrev first : SpinSpace 2 := EuclideanSpace.single 0 1

theorem first_corr (β : Band) (x : Site) :
    2 * corr (XY.freeState β) (probe (XY.freeState β) first) x = spinTwoPoint (XY.freeState β) x := by
  have hz := magnetization_free (XY.freeState_free (in_band β.property).1.le)
  have hi := input β
  simp only [corr, probe_apply, hz, sub_zero, first, EuclideanSpace.inner_single_left,
    starRingEnd_apply, star_trivial, one_mul, hi.symmetric.coordinate_pair
      hi.reflected.stationary]
  norm_num
  ring

variable {β : Band} {w : Point 2 → ℝ} {A : ℝ → ℝ}

theorem profile_le (hw : Spectrum (corr (XY.freeState β) (probe (XY.freeState β) first)) w)
    (ha : SharpProfile w A) {n : ℕ} (hn : 0 < n) :
    A (n : ℝ)⁻¹ ≤ 27 * X β n := by
  have hs := hw.scale (by norm_num : (0 : ℝ) ≤ 2)
  have ht : SpinSpectrum (XY.freeState β) (fun p => 2 * w p) :=
    ⟨hs.integrable, hs.nonneg, fun x => (first_corr β x).symm.trans (hs.coefficient x)⟩
  have hu := (ha.scale (by norm_num : (0 : ℝ) ≤ 2)).axial.le_susceptibility ht
    (input β).positive.twoPoint_nonneg hn
  unfold X
  linarith only [hu]

theorem profile_one_le (hw : Spectrum (corr (XY.freeState β) (probe (XY.freeState β) first)) w)
    (ha : SharpProfile w A) : A 1 ≤ 27 * X betaChi 1 := by
  have h := profile_le hw ha (n := 1) one_pos
  rw [Nat.cast_one,inv_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ => Threshold.free_twoPoint_mono
      (in_band β.property).1.le β.property.2 x) (by norm_num))

theorem rescaled_one_le (hw : Spectrum (corr (XY.freeState β) (probe (XY.freeState β) first)) w)
    (ha : SharpProfile w A) (j : ℕ) :
    renormalizedProfile A (multiplier β j) (scale j) 1 ≤ 27 := by
  have he : (multiplier β j / (scale j).val) ^ 2 = (X β (2^j))⁻¹ := by
    rw [multiplier,scale,Decay.Flat.factor_div,inv_pow,Real.sq_sqrt (positive
      (in_band β.property) _).le]
  have hx := positive (in_band β.property) (2^j)
  rw [renormalizedProfile, ← mul_pow, ← div_eq_mul_inv, he, mul_one,
    scale, Decay.Flat.inverseMesh_mesh, min_eq_right
      (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)), inv_mul_le_iff₀ hx, mul_comm]
  simpa only [Nat.cast_pow,Nat.cast_two] using profile_le hw ha (n := 2^j) (by positivity)

theorem tendsto_variance {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}
    (hl : HasFieldLimit atTop (fun i => row (b i) (u i)) P)
    {W : ℕ → Point 2 → ℝ}
    (hw : ∀ i, Spectrum (corr (XY.freeState (b i)) (probe (XY.freeState (b i)) first)) (W i))
    (f : RealTest) (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun i => ∫ q, renormalizedDensity (W i) (multiplier (b i) (u i)) (scale (u i)) q *
      ‖sampledTransform (spacing (scale (u i))) f q‖ ^ 2) atTop
      (𝓝 (∫ ω, (ω (componentTest 0 f)) ^ 2 ∂P.toMeasure)) := by
  have ht : HasFieldLimit atTop (fun i => (XY.freeState (b i)).map
      (fun σ => multiplier (b i) (u i) • fluctuation 0 (scale (u i)) σ)) P := hl
  have hv := (ht.2 2 fun _ => directionTest first f).2.2
  simp only [OrderedPhase.Flat.mixedMoment_smul_fluctuation] at hv
  simp only [mixedMoment,Fin.prod_univ_two,← sq] at hv
  refine hv.congr fun i => ?_
  have he := integral_fluctuation_eq (input (b i)).reflected.stationary (hw i) (scale (u i)) f hf
  rw [magnetization_free (XY.freeState_free (in_band (b i).property).1.le)] at he
  simp only [mul_pow, integral_const_mul, he, renormalizedDensity, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
