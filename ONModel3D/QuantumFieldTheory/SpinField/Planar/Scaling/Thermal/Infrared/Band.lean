module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Projection
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A radial vector with growth below the common gap must lie on the
first singlet line. This uses the spectral estimate only in the
centered, internally invariant, cubically invariant space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- The dyadic action of radial dilation on the symmetry sector.
`test` pairs with the exterior magnetic windows at unit scale. -/
structure Band (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (e α : ℝ) where
  singlet : E
  coefficient : E →L[ℝ] ℝ
  dilate : E →L[ℝ] E
  test : E →L[ℝ] ℝ
  positive : 0 < test singlet
  eigen : dilate singlet = (2 : ℝ)^(-e) • singlet
  gap : ∀ (j : ℕ) (x : E), ‖(dilate ^ j) x - coefficient ((dilate ^ j) x) • singlet‖ ≤
    ((2 : ℝ)^j)^(-(e+4*α)) * ‖x‖

namespace Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {e α : ℝ} (B : Band E e α)

/-- The bound on the vectors at every fixed inner radius, as in
Ir3 (2) or Ir8 (8). -/
def Reachable (v : E) : Prop :=
  ∃ C : ℝ, ∀ j : ℕ, ∃ x : E, (B.dilate ^ j) x = v ∧ ‖x‖ ≤ C * ((2 : ℝ)^j)^(e+α)

variable {B} {v : E}

theorem Reachable.pure (h : B.Reachable v) (hα : 0 < α) :
    v = B.coefficient v • B.singlet := by
  obtain ⟨C, hc⟩ := h
  have hz := ((tendsto_rpow_neg_atTop (show 0 < 3*α by positivity)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))).const_mul C
  rw [mul_zero] at hz
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hz
  filter_upwards with j
  obtain ⟨x, he, hx⟩ := hc j
  have hg := B.gap j x
  rw [he] at hg
  refine hg.trans ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_)
  dsimp only [Function.comp_def]
  rw [mul_left_comm, ← Real.rpow_add (by positivity), show -(e+4*α)+(e+α) = -(3*α) by ring]

theorem Reachable.read (h : B.Reachable v) (hα : 0 < α) :
    B.test v = B.coefficient v * B.test B.singlet ∧
    B.test (B.dilate v) = (2 : ℝ)^(-e) * (B.coefficient v * B.test B.singlet) ∧
    (B.coefficient v = 0 → v = 0) := by
  have he := h.pure hα
  have hf := congrArg B.test he
  rw [map_smul, smul_eq_mul] at hf
  refine ⟨hf, ?_, fun hz => by rw [he, hz, zero_smul]⟩
  have ht := congrArg (fun x => B.test (B.dilate x)) he
  simp only [map_smul, B.eigen, smul_eq_mul] at ht
  exact ht.trans (mul_left_comm _ _ _)

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
