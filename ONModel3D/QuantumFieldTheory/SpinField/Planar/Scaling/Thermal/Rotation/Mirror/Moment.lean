module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Word
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardSample

/-! Reflection of arbitrary polynomials of the limiting field. Each
monomial uses the multiplier of its own row in every slot, so the
polynomials may contain terms of different degrees. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Critical.Rotation (MirrorState)
open OrderedPhase OrderedPhase.Wick
open ConstructiveQFT.Model.Ising3D.ScalingLimit (FieldMirror)

namespace Mirror

variable {N : ℕ+} {ι : Type} {l : Filter ι}
  {ν : ι → ProbabilityMeasure (SpinConfiguration N)} {P : FieldLaw N}
  {v : ι → SpinSpace N} {s : ι → ℝ} {R : ι → Scale}
  {I J : Type*} [Fintype I] [Fintype J]

private theorem grid (m : FieldMirror) (r : Scale) (x : Site) :
    samplePoint r (m.site x) = m.reflect (samplePoint r x) := by
  rw [samplePoint_eq_latticePoint, samplePoint_eq_latticePoint, m.reflect_grid]

variable (hl : HasFieldLimit l (fun k => (ν k).map
  (fun σ => s k • fluctuation (v k) (R k) σ)) P)

include hl in
private theorem fixed_scaled (k : ι) :
    HasFieldLimit atTop
      (fun _ : ℕ => (ν k).map (fun σ => s k • fluctuation (v k) (R k) σ))
      ((ν k).map (fun σ => s k • fluctuation (v k) (R k) σ)) :=
  ⟨tendsto_const_nhds, fun n f =>
    ⟨(hl.2 n f).2.1 k, fun _ => (hl.2 n f).2.1 k, tendsto_const_nhds⟩⟩

variable [l.NeBot] {m : FieldMirror} (hr : ∀ k, MirrorState (ν k) m)

include hl hr in
theorem polynomial_symmetry (c : I → ℝ) {p : I → ℕ} (f f' : ∀ i, Fin (p i) → SpinTest N)
    (d : J → ℝ) {q : J → ℕ} (g g' : ∀ i, Fin (q i) → SpinTest N)
    (hf : ∀ i j x, f' i j x = f i j (m.reflect x))
    (hg : ∀ i j x, g' i j x = g i j (m.reflect x)) :
    (∫ ω, fieldPolynomial c f ω * fieldPolynomial d g' ω ∂P.toMeasure) =
      ∫ ω, fieldPolynomial c f' ω * fieldPolynomial d g ω ∂P.toMeasure := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_integral_fieldPolynomial_mul hl c f d g')
    (tendsto_integral_fieldPolynomial_mul hl c f' d g) (.of_forall fun k => ?_)
  exact integral_reflectedPolynomial_symm_scaled (s := fun _ => s k) (R := fun _ => R k)
    (hr k).preserving m.reflect_involutive (grid m) (fixed_scaled hl k) c f f' d g g' hf hg

include hl hr in
theorem polynomial_nonneg (c : I → ℝ) {p : I → ℕ} (f f' : ∀ i, Fin (p i) → SpinTest N)
    (hc : ∀ i j, HasCompactSupport (⇑(f i j)))
    (hs : ∀ i j x, m.level x ≤ 0 → f i j x = 0)
    (hf : ∀ i j x, f' i j x = f i j (m.reflect x)) :
    0 ≤ ∫ ω, fieldPolynomial c f ω * fieldPolynomial c f' ω ∂P.toMeasure := by
  refine ge_of_tendsto' (tendsto_integral_fieldPolynomial_mul hl c f c f') fun k => ?_
  refine integral_reflectedPolynomial_nonneg_scaled (s := fun _ => s k) (R := fun _ => R k)
    (hr k).positive m.reflect_involutive (grid m) (fixed_scaled hl k) c f f' hc
    (.of_forall fun _ i j x hx => ?_) hf
  have hh : m.height x ≤ 0 := le_of_not_gt hx
  apply hs i j
  rw [samplePoint_eq_latticePoint, m.level_grid]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (R k).property.le) (by exact_mod_cast hh)

end Mirror

/-- The polynomials, translations and continuity all refer to the
original limit in the mass window, with no second extraction. -/
theorem InWindow.momentData {D : ℝ} {P : FieldLaw 2} (h : InWindow D P) : MomentData P := by
  obtain ⟨b, u, _, _, hlim⟩ := id h
  have hl : HasFieldLimit atTop (fun k => (XY.freeState (b k)).map
      (fun σ => multiplier (b k) (u k) • fluctuation 0 (scale (u k)) σ)) P := hlim
  have hr (w : Normal) (k : ℕ) : MirrorState (XY.freeState (b k)) w.mirror := by
    cases w with
    | axis i => exact MirrorState.axis (input (b k)).reflected i
    | diagonal i j hij => exact MirrorState.negativeDiagonal (input (b k)).reflected i j hij
  refine ⟨fun n f => (hl.2 n f).1, h.moment_continuous, fun x _ f => h.moment_shift x f, ?_, ?_⟩
  · intro w a d
    have he := Mirror.polynomial_symmetry hl (hr w)
      (fun _ : Fin 1 => 1) (p := fun _ => a.n) (fun _ => a.test) (fun _ => (a.flip w).test)
      (fun _ : Fin 1 => 1) (q := fun _ => d.n) (fun _ => d.test) (fun _ => (d.flip w).test)
      (fun _ => a.flip_apply w) (fun _ => d.flip_apply w)
    simpa only [wordPair, Word.read, fieldPolynomial, Fin.sum_univ_one, one_mul] using! he.symm
  · intro w I _ c a ha
    have hp := Mirror.polynomial_nonneg hl (hr w) c (p := fun i => (a i).n)
      (fun i => (a i).test) (fun i => ((a i).flip w).test) (fun i => (ha i).1)
      (fun i j x hx => (ha i).2 j x (by rwa [← w.mirror_level])) (fun i => (a i).flip_apply w)
    have he := integral_fieldPolynomial_mul (μ := P) (fun n f => (hl.2 n f).1)
      c (n := fun i => (a i).n) (fun i => (a i).test)
      c (m := fun i => (a i).n) (fun i => ((a i).flip w).test)
    simpa only [wordPair_eq, Word.flip] using hp.trans_eq he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
end
