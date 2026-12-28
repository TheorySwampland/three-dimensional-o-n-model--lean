module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total.Ceiling
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The local angular bounds and raw pulse assumptions yield a
bounded potential. Neither an intrinsic angular limit nor an integral
budget for the continuum secants is needed as an additional input. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total

open Filter MeasureTheory Set Critical Critical.Interaction NonGaussian Orbit Potential
open Equator.Window (table)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {δ : FieldLaw 2 → ℝ} {f : ℕ → FieldLaw 2 → ℝ}
  {G L : ℝ → ℝ → ℝ} {X : ℝ → ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
  {x y : Ω → ℝ} {R : ℝ} {F : ℝ × ℝ → ℝ} {z c C D B K H E : ℝ}

theorem of_ceiling (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (T : Secant ν S p δ) (hlat : T.lattice = sample L X)
    (hx : Measurable x) (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Equator.Window.Pulse.Average L X G ρ x y) (hs : Equator.Window.Secant F G z c C)
    (hD : 0 ≤ D) (hd : ∀ᶠ k in atTop, ∀ᶠ s in atTop, |table F z k s| ≤ D) :
    let m := potential (timeAct p) (slope T.field)
    (∀ P ∈ clusterLaws ν S p, -(4 * D) ≤ m P ∧ m P ≤ 0) ∧
      Increment (clusterLaws ν S p) (timeAct p) m δ ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) := by
  have hb (P : FieldLaw 2) (hP : P ∈ clusterLaws ν S p) :=
    remaining_of_ceiling hν hS hp T hlat hx hxy ha hs hd hP
  refine ⟨?_, probe_extended hν hS hp (T.lowerSemicontinuousOn hν hS hp)
    (fun P hP => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb P hP))
    (fun _ hP => T.nonneg hP) (fun _ hP => T.pos_iff hP) ?_⟩
  · intro P hP
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb P hP)
    rw [ENNReal.toReal_ofReal (by positivity)] at h
    have hh := (le_div_iff₀' (half_pos Real.pi_pos)).mp h
    unfold potential
    exact ⟨by linarith only [hh], neg_nonpos.mpr (mul_nonneg Real.pi_pos.le ENNReal.toReal_nonneg)⟩
  · intro P hP hfin
    rw [T.value P hP, Potential.deficit, ite_eq_right hfin]

/-- A finite bound at arbitrarily fine individual apertures suffices.
The transport argument obtains one uniform angular ceiling first. -/
theorem of_pulse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : ArmLimit ν S p L X f)
    (hl : Equator.Window.Pulse.Lattice L X B K H E) (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E)
    (hx : Measurable x) (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Equator.Window.Pulse.Average L X G ρ x y) (hs : Equator.Window.Secant F G z c C)
    (hc : 0 < c) (hloc : Local (table F z)) :
    let m := potential (timeAct p) (slope f)
    (∃ M : ℝ, 0 ≤ M ∧ ∀ P ∈ clusterLaws ν S p, -M ≤ m P ∧ m P ≤ 0) ∧
      Increment (clusterLaws ν S p) (timeAct p) m (Potential.deficit f) ∧
      UpperSemicontinuousOn m (clusterLaws ν S p) := by
  obtain ⟨T, hf, hlat⟩ := h.secant hl hK hH hE
  obtain ⟨D, hD, hd⟩ := hloc.of_pulse hs hc hl hK hH hE hxy ha
  have hi := of_ceiling hν hS hp T hlat hx hxy ha hs hD hd
  rw [hf] at hi
  exact ⟨⟨4 * D, by positivity, hi.1⟩, hi.2⟩

theorem fixed_of_pulse (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : ArmLimit ν S p L X f)
    (hl : Equator.Window.Pulse.Lattice L X B K H E) (hK : 0 ≤ K) (hH : 0 < H) (hE : 0 < E)
    (hx : Measurable x) (hxy : ∀ᵐ r ∂ρ, |x r| ≤ R ∧ |y r| ≤ R)
    (ha : Equator.Window.Pulse.Average L X G ρ x y) (hs : Equator.Window.Secant F G z c C)
    (hc : 0 < c) (hloc : Local (table F z)) {A : FieldLaw 2 → ℝ} {r : ℝ}
    (a : Axis (clusterLaws ν S p) (timeAct p) (Potential.deficit f) A r) :
    let fixedSet := fixed (clusterLaws ν S p) (timeAct p)
    fixedSet.Nonempty ∧ IsCompact fixedSet ∧
      ∀ P ∈ fixedSet, Scales P (dimension p P) ∧ A (timeAct p r P) = A P ∧
        ∀ u, slope f (timeAct p u P) = 0 := by
  have := OrderedPhase.fieldLaw_t2Space 2
  obtain ⟨_, hi, hu⟩ := of_pulse hν hS hp h hl hK hH hE hx hxy ha hs hc hloc
  have hn := (probe_evolution hν hS hp hi hu).fixed_nonempty
    (clusterLaws_compact hν hS hp) (cluster_nonempty hν hS hp) a
  refine ⟨hn, fixed_compact hν hS hp, fun P hP =>
    ⟨(scales_iff hν hS hp hP).mpr rfl, congrArg A (hP.2 r), fun u => ?_⟩⟩
  have hz := (hi.fixed_subset_equality hP).2 u
  unfold Potential.deficit at hz
  split at hz
  · exact absurd hz one_ne_zero
  · rename_i hfin
    exact (ENNReal.toReal_eq_zero_iff _).mp hz |>.resolve_right hfin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Total
