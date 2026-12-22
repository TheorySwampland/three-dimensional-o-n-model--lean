module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Truncation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Spin

/-! Both charge signs are boundary directions of the two-component Lee–Yang cone. A marked list reads exactly the monomial with the prescribed radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe

open MeasureTheory Occupation
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {g : Graph I E} {q r w : I → ℝ} {a b x : I} {p n : I → ℕ}
    {T : Table I} {k m : ℕ}

open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LeeYang (projection mean continuous_projection)
open StatisticalMechanics.LayerBridge.Capacity (mean_add mean_const_mul)
open Prediction hiding unit
open Projection
open scoped ComplexConjugate

open StatisticalMechanics.LeeYang
open LeeYang.Truncation
open scoped Topology

abbrev Beam (I : Type) := Axis I 2 → ℝ

def magnet (w q : I → ℝ) : Beam I := beam (fun x => 2 * profile w q x) 0

omit [Fintype I] [DecidableEq I] in
theorem magnet_causal (hw : 0 ≤ w) (q : I → ℝ) : magnet w q ∈ causal I 0 := by
  refine ⟨rfl,fun x => ?_⟩
  have hn := profile_nonneg hw q x
  constructor
  · exact mul_nonneg zero_le_two hn
  have he : (Finset.univ.erase (0:Fin (2:ℕ+))) = {1} := by decide
  rw [he,Finset.sum_singleton,magnet,beam_some,ite_eq_right (by decide),zero_pow (by decide)]
  exact sq_nonneg _

omit [DecidableEq I] in
theorem magnet_signal (w q : I → ℝ) (σ : I → Spin 2) :
    signal 0 (magnet w q) σ = -Complex.I * (field w q σ : ℂ) := by
  rw [magnet,signal_projection]
  simp only [phase,ite_true,field,projection,Finset.mul_sum,mul_assoc]

def pole (q : I → ℝ) (x : I) (s : ℝ) : Beam I :=
  beam (Pi.single x (Real.sqrt (q x))) 0 +
    beam (Pi.single x (s * Real.sqrt (q x))) 1

omit [Fintype I] in
theorem pole_causal (q : I → ℝ) (x : I) {s : ℝ} (hs : s^2 = 1) :
    pole q x s ∈ causal I 0 := by
  have hv (y : Axis I 2) : pole q x s y =
      beam (Pi.single x (Real.sqrt (q x))) (0 : Fin (2:ℕ+)) y +
        beam (Pi.single x (s * Real.sqrt (q x))) (1 : Fin (2:ℕ+)) y := rfl
  refine ⟨by rw [hv,beam_none,beam_none,zero_add],fun j => ?_⟩
  have he : (Finset.univ.erase (0:Fin (2:ℕ+))) = {1} := by decide
  rw [he,Finset.sum_singleton]
  have e0 : pole q x s (some (j,0)) = (Pi.single x (Real.sqrt (q x)) : I → ℝ) j := by
    rw [hv,beam_some,beam_some,ite_eq_left rfl,ite_eq_right (by decide),add_zero]
  have e1 : pole q x s (some (j,1)) = (Pi.single x (s * Real.sqrt (q x)) : I → ℝ) j := by
    rw [hv,beam_some,beam_some,ite_eq_right (by decide),ite_eq_left rfl,zero_add]
  rw [e0,e1]
  by_cases hj : j = x
  · subst j
    simp [mul_pow,hs,Real.sqrt_nonneg]
  simp [Pi.single_eq_of_ne hj]

theorem pole_signal (q : I → ℝ) (x : I) (s : ℝ) (σ : I → Spin 2) :
    signal 0 (pole q x s) σ =
      -Complex.I * (((Real.sqrt (q x)) : ℂ) *
        ((σ x).val 0 + Complex.I * s * (σ x).val 1)) := by
  rw [pole,signal_add,signal_projection,signal_projection,phase,ite_eq_left rfl,phase,
    ite_eq_right (by decide)]
  simp [projection,Pi.single_apply,ite_mul]
  linear_combination ((Real.sqrt (q x)):ℂ) * s * (σ x).val 1 * Complex.I_sq

theorem plus_signal (q : I → ℝ) (x : I) (σ : I → Spin 2) :
    signal 0 (pole q x 1) σ = -Complex.I * Clone.amplitude q (XY.points I σ) x := by
  rw [pole_signal,Clone.amplitude]
  have he : ((XY.points I σ x):ℂ) = (↑((σ x).val 0) : ℂ)+Complex.I*↑((σ x).val 1) := by
    apply Complex.ext
    · simpa using! Residence.re_point (σ x)
    · simpa using! Harmonic.Magnetic.im_point (σ x)
  rw [he,Complex.ofReal_one,mul_one]

theorem minus_signal (q : I → ℝ) (x : I) (σ : I → Spin 2) :
    signal 0 (pole q x (-1)) σ = -Complex.I * conj (Clone.amplitude q (XY.points I σ) x) := by
  have hh := congrArg (starRingEnd ℂ) (plus_signal q x σ)
  rw [map_mul,map_neg,Complex.conj_I,neg_neg,pole_signal] at hh
  rw [pole_signal,neg_mul,neg_mul Complex.I (conj _),← hh]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Probe
end
