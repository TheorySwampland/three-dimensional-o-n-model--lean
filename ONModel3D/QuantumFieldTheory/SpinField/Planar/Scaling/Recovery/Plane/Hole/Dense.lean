module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Risk

/-! Bounded observables of the actual time-zero plane are approximated
in squared loss by bounded readings of finitely many of its digits. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Dense

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane (Bit word)
open Scaling.Equator.Plane.Bridge (Row hit)
open Recovery.Block.Refresh (clip clip_bound clip_eq)
open scoped ComplexInnerProductSpace Real

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

private theorem table_of_span {v : Light.Plane.Whole ν}
    (hv : v ∈ Submodule.span ℂ {v | ∃ (s : Finset Bit) (x : Row s), Light.Plane.atom ν x = v}) :
    ∃ (s : Finset Bit) (a : UniqueCFT.Entropy.Pattern s → ℂ), ⇑v.val =ᵐ[ν.toMeasure]
      fun σ => a (readPattern s (word σ)) := by
  classical
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s,w,rfl⟩ := hv
    refine ⟨s, fun x => if x = w then 1 else 0, (Light.Plane.atom_ae ν w).mono ?_⟩
    intro σ hσ
    rw [hσ]
    change (hit w).indicator (fun _ => (1:ℂ)) σ = if readPattern s (word σ) = w then 1 else 0
    by_cases h : readPattern s (word σ) = w
    · rw [Set.indicator_of_mem (show σ ∈ hit w from h), ite_eq_left h]
    · rw [Set.indicator_of_notMem (show σ ∉ hit w from h), ite_eq_right h]
  | zero =>
    exact ⟨∅, fun _ => 0, Lp.coeFn_zero _ _ _⟩
  | add v w _ _ hv hw =>
    obtain ⟨s,a,ha⟩ := hv
    obtain ⟨t,b,hb⟩ := hw
    refine ⟨s ∪ t, fun x => a (Light.Wave.restrictBits subset_union_left x) +
      b (Light.Wave.restrictBits subset_union_right x), ?_⟩
    filter_upwards [Lp.coeFn_add v.val w.val, ha, hb] with σ h h₁ h₂
    change (v.val + w.val) σ = _
    rw [h, Pi.add_apply, h₁, h₂]
    rfl
  | smul c v _ hv =>
    obtain ⟨s,a,ha⟩ := hv
    refine ⟨s, fun x => c * a x, ?_⟩
    filter_upwards [Lp.coeFn_smul c v.val, ha] with σ h h₁
    change (c • v.val) σ = _
    rw [h, Pi.smul_apply, h₁, smul_eq_mul]

private theorem clip_sub_le (z : ℂ) {y : ℝ} (hy : |y| ≤ 1) :
    |clip z.re-y| ≤ ‖z-(y:ℂ)‖ := by
  calc
    _ = |clip z.re-clip y| := by rw [clip_eq hy]
    _ ≤ |min 1 z.re-min 1 y| := by
      unfold clip
      rw [max_comm (-1) (min 1 z.re), max_comm (-1) (min 1 y)]
      exact abs_max_sub_max_le_abs _ _ _
    _ ≤ |z.re-y| := by
      simpa only [sub_self, abs_zero, max_eq_right (abs_nonneg (z.re-y))] using
        abs_min_sub_min_le_max (1:ℝ) z.re 1 y
    _ ≤ _ := by
      simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z-(y:ℂ))

/-- Any real, face-measurable unit reading admits arbitrarily accurate
unit readings on a finite digit table. -/
theorem approximate {f : SpinConfiguration 2 → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : Measurable[Recovery.Plane.face] f) (hb : ∀ σ, |f σ| ≤ 1) :
    ∃ r : Reading, (∫ σ, (r.value σ-f σ)^2 ∂ν.toMeasure) ≤ ε := by
  let F (σ : SpinConfiguration 2) : ℂ := f σ
  have hF : Measurable[Recovery.Plane.face] F := Complex.continuous_ofReal.measurable.comp hf
  have hm : MemLp F 2 ν.toMeasure :=
    MemLp.of_bound (hF.mono Recovery.Plane.face_le le_rfl).aestronglyMeasurable 1
      (.of_forall fun σ => by simpa only [F, Complex.norm_real, Real.norm_eq_abs] using hb σ)
  let u : Light.Plane.Whole ν := ⟨hm.toLp F,
    mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨F, hF.stronglyMeasurable, hm.coeFn_toLp⟩⟩
  have hu : u ∈ (Submodule.span ℂ
    {v | ∃ (s : Finset Bit) (x : Row s), Light.Plane.atom ν x = v}).topologicalClosure := by
    rw [Light.Plane.atom_dense]
    trivial
  obtain ⟨v, hv, he⟩ := Metric.mem_closure_iff.mp hu (√ε) (Real.sqrt_pos.mpr hε)
  obtain ⟨s,a,ha⟩ := table_of_span ν hv
  let r : Reading := ⟨s, fun x => clip (a x).re, fun x => clip_bound (a x).re⟩
  refine ⟨r, ?_⟩
  let d := v.val-u.val
  have hd : ‖d‖ < √ε := by
    rw [dist_comm, dist_eq_norm] at he
    exact he
  have hnorm : (∫ σ, ‖d σ‖^2 ∂ν.toMeasure) = ‖d‖^2 := by
    symm
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
    simp_rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    simp_rw [← Complex.ofReal_pow]
    change (∫ σ, ((‖d σ‖^2 : ℝ) : ℂ) ∂ν.toMeasure).re = _
    rw [integral_complex_ofReal (f := fun σ => ‖d σ‖^2), Complex.ofReal_re]
  have hi : Integrable (fun σ => ‖d σ‖^2) ν.toMeasure := (Lp.memLp d).integrable_norm_pow'
  have hpoint : (fun σ => (r.value σ-f σ)^2) ≤ᵐ[ν.toMeasure] fun σ => ‖d σ‖^2 := by
    filter_upwards [Lp.coeFn_sub v.val u.val, ha, hm.coeFn_toLp] with σ h h₁ h₂
    change u.val σ = F σ at h₂
    change d σ = _ at h
    rw [h, Pi.sub_apply, h₁, h₂]
    have hclip := clip_sub_le (a (readPattern s (word σ))) (hb σ)
    rw [← sq_abs (r.value σ-f σ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hclip 2
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi hpoint).trans ?_
  rw [hnorm, ← Real.sq_sqrt hε.le]
  exact pow_le_pow_left₀ (norm_nonneg _) hd.le 2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Dense
end
