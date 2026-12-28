module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Decay
public import Mathlib.Analysis.Normed.Operator.Mul
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.LocalPair

/-! # Uniform fourth-difference control of a translated correlation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate


open NonGaussian
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)
open Spectrum (HalfWord along)

variable {ν : Grid.Law} {N : Normal} {F G : Observable} {w : Site}


private theorem delay {f : ℤ → ℝ} {m : ℕ} {C D : ℝ}
    (h : Moments f m C) (u : ℕ) (hD : C ≤ D) : Moments f (m+u) D := by
  obtain ⟨φ,hφ,he⟩ := h
  let W := ContinuousLinearMap.mul ℂ C(UnitInterval,ℂ) (monomial u)
  have hw : ‖W‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_mul_apply_le ℂ C(UnitInterval,ℂ) _).trans ?_
    exact (ContinuousMap.norm_le _ zero_le_one).mpr fun x => by
      change ‖(x.val:ℂ)^u‖ ≤ (1:ℝ)
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.property.1]
      exact pow_le_one₀ x.property.1 x.property.2
  refine ⟨φ.comp W, (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (hφ.trans hD)), ?_⟩
  intro n
  have hw' : W (monomial n) = monomial (u+n) := by
    apply ContinuousMap.ext
    intro x
    exact (pow_add (x.val:ℂ) u n).symm
  rw [ContinuousLinearMap.comp_apply,hw',he, Nat.cast_add, Nat.cast_add,add_assoc]

private theorem row_moved (hν : IsFreeBoundaryState betaChi ν) (hw : N.ht w = 0)
    (F : Observable) (j : ℤ) :
    row ν N (move (j • w) F) (move (j • w) F) 0 = row ν N F F 0 := by
  have h := row_translate hν hw F F 0 0 0
  simp only [sub_self, zero_smul, move_zero] at h
  rw [row_translate hν hw, sub_self, h]

private theorem positive (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local ν F) (hG : Local ν G) (hw : N.ht w = 0) :
    ∃ (m : ℕ) (C : ℝ), ∀ j : ℤ, Moments (fun i => trace ν N.v w F G i j) m C := by
  obtain ⟨m,A,B,hA,hB,he⟩ := cut hν N hF hG
  refine ⟨m, (row ν N A A 0 + row ν N B B 0) / 2, fun j => ?_⟩
  have hA' : Side ν N (move (j • w) A) := hA.move hν (by rw [map_zsmul,hw,smul_zero])
  obtain ⟨φ,hφ,hr⟩ := row_moments hν hA' hB
  rw [row_moved hν hw] at hφ
  refine ⟨φ,hφ,fun n => ?_⟩
  have h := row_translate hν hw A B n 0 j
  simp only [zero_smul, move_zero, sub_zero] at h
  simp only [hr,h,he]

private theorem trace_bounded (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local ν F) (hG : Local ν G) (v w : Site) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i j : ℤ, |trace ν v w F G i j| ≤ D := by
  refine ⟨Real.sqrt (∫ σ, F σ ^ 2 ∂ν.toMeasure) * Real.sqrt (∫ σ, G σ ^ 2 ∂ν.toMeasure),
    by positivity, fun i j => ?_⟩
  let t := i • v + j • w
  have hi := (memLp_two_iff_integrable_sq hF.mem.aestronglyMeasurable).mp hF.mem
  have hg := (hG.move hν t).mem
  have hj := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hb := OrderedPhase.Wick.abs_integral_mul_le_sqrt hi hj
  have he : (∫ σ, move t G σ ^ 2 ∂ν.toMeasure) = (∫ σ, G σ ^ 2 ∂ν.toMeasure) :=
    (Posterior.shift_preserving hν t).integral_comp' (fun σ => G σ ^ 2)
  rw [he] at hb
  exact hb

/-- The same decay constant works on every transverse translate.
The delays at the two ends need not agree. -/
theorem trace_decay (hν : IsFreeBoundaryState betaChi ν)
    (hF : Local ν F) (hG : Local ν G) (hw : N.ht w = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ j : ℤ, Decay (fun i => trace ν N.v w F G i j) B := by
  obtain ⟨m,A,hA⟩ := positive hν hF hG hw
  have hn : N.ht (-w) = 0 := by rw [map_neg, hw, neg_zero]
  obtain ⟨n,B,hB⟩ := positive hν hG hF hn
  obtain ⟨D,hD,hd⟩ := trace_bounded hν hF hG N.v w
  let C := max D (max A B)
  have h₁ : D ≤ C := le_max_left _ _
  have h₂ : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨E,hE,he⟩ := moments_decay (m+n) C (hD.trans h₁)
  refine ⟨E,hE,fun j => he _ (fun i => (hd i j).trans h₁) (delay (hA j) n h₂) ?_⟩
  simp only [trace_swap hν, Nat.add_comm m n]
  exact delay (hB j) m h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
