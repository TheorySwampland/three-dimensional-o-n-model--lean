module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Control
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Spectrum
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Polarization
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Control

/-! Polarize the positive reflected moments and apply the resulting
bounds to rows of the shifted diagonal table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace

open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Stress.Fixed.Construction.Mesh.Rotation.Cone
open Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : Grid.Law} {N : Normal} {F G : Observable}

private theorem centered_functional (hν : IsReflectionPositiveState ν.toMeasure)
    (hF : Side ν N F) :
    ∃ P : C(UnitInterval, ℂ) →L[ℂ] ℂ, ‖P‖ ≤ N.pair ν.toMeasure 0 F F 0 ∧
      ∀ n : ℕ, P (monomial n) = (N.pair ν.toMeasure 0 F F n : ℂ) := by
  obtain ⟨A, hA, hs, he⟩ := hF
  obtain ⟨m, hm⟩ := StatisticalMechanics.Stiffness.Continuity.pair_moments N
    hν hA hs he
  refine ⟨Transfer.expectation m, ?_, ?_⟩
  · rw [← hm 0]
    simp only [pow_zero, integral_const, smul_eq_mul, mul_one]
    refine (Transfer.expectation m).opNorm_le_bound (measureReal_nonneg) fun f => ?_
    change ‖∫ t, f t ∂m.toMeasure‖ ≤ _
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (.of_forall f.norm_coe_le_norm)
  · intro n
    change (∫ t, monomial n t ∂m.toMeasure) = _
    rw [← hm n, ← integral_complex_ofReal]
    simp only [Diagonal.monomial, ContinuousMap.coe_mk, Complex.ofReal_pow]

theorem row_moments (hν : IsReflectionPositiveState ν.toMeasure)
    (hF : Side ν N F) (hG : Side ν N G) :
    ∃ φ : C(UnitInterval, ℂ) →L[ℂ] ℂ, ‖φ‖ ≤ (Diagonal.row ν N F F 0 + Diagonal.row ν N G G 0) / 2 ∧
      ∀ n : ℕ, φ (monomial n) = (Diagonal.row ν N F G n : ℂ) := by
  obtain ⟨U, bU, eU⟩ := centered_functional hν ((hF.smul 1).add hG)
  obtain ⟨V, bV, eV⟩ := centered_functional hν ((hF.smul (-1)).add hG)
  obtain ⟨A, _, _, hF⟩ := hF
  obtain ⟨B, _, _, hG⟩ := hG
  let u := ∫ σ, F σ ∂ν.toMeasure
  let v := ∫ σ, G σ ∂ν.toMeasure
  let p : UnitInterval := ⟨1, zero_le_one, le_rfl⟩
  let δ : C(UnitInterval, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ p
  have hd : ‖δ‖ ≤ 1 :=
    δ.opNorm_le_bound zero_le_one (fun f => by rw [one_mul]; exact f.norm_coe_le_norm p)
  have hm := hν
  have hp := N.pair_smul_add_self hm 0 hF.memLp hG.memLp
  have bound (a : ℂ) (P : C(UnitInterval, ℂ) →L[ℂ] ℂ) : ‖a • P‖ ≤ ‖a‖ * ‖P‖ := by
    refine (a • P).opNorm_le_bound (by positivity) fun f => ?_
    change ‖a * P f‖ ≤ ‖a‖ * ‖P‖ * ‖f‖
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.le_opNorm f) (norm_nonneg _)
  refine ⟨(4 : ℂ)⁻¹ • (U - V) + ((u * v : ℝ) : ℂ) • δ, ?_, ?_⟩
  · refine (norm_add_le ((4 : ℂ)⁻¹ • (U - V)) (((u * v : ℝ) : ℂ) • δ)).trans ?_
    refine (add_le_add (bound ((4 : ℂ)⁻¹) (U - V))
      (bound ((u * v : ℝ) : ℂ) δ)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_inv]
    have h₁ := (norm_sub_le U V).trans (add_le_add bU bV)
    rw [hp, hp, Transfer.pair_eq N hm hF hF, Transfer.pair_eq N hm hG hG,
      Nat.cast_zero, sub_zero] at h₁
    have h₂ : |u * v| * ‖δ‖ ≤ (u * u + v * v) / 2 := by
      refine (mul_le_of_le_one_right (abs_nonneg (u * v)) hd).trans ?_
      exact abs_le.mpr ⟨by linarith [sq_nonneg (u + v)], by linarith [sq_nonneg (u - v)]⟩
    simp only [Diagonal.row, Nat.cast_zero, neg_zero]
    rw [show ‖(4 : ℂ)‖ = (4 : ℝ) by norm_num]
    unfold u v at h₂ ⊢
    linarith only [h₁, h₂]
  · intro n
    have he : δ (monomial n) = 1 := by
      change ((1 : ℝ) : ℂ) ^ n = 1
      rw [Complex.ofReal_one, one_pow]
    change (4 : ℂ)⁻¹ * (U (monomial n) - V (monomial n)) +
      ((u * v : ℝ) : ℂ) * δ (monomial n) = _
    rw [he, eU, eV, hp, hp,
      Transfer.pair_eq N hm hF hG, zero_sub]
    dsimp [u, v, Diagonal.row]
    push_cast
    ring

variable {w : Site}

private theorem row_moved (hν : IsReflectionPositiveState ν.toMeasure) (hw : N.ht w = 0)
    (F : Observable) (j : ℤ) :
    Diagonal.row ν N (move (j • w) F) (move (j • w) F) 0 = Diagonal.row ν N F F 0 := by
  have h := row_translate hν hw F F 0 0 0
  simp only [sub_self, zero_smul, move_zero] at h
  rw [row_translate hν hw, sub_self, h]

private theorem positive (hν : IsReflectionPositiveState ν.toMeasure)
    (hF : Local ν F) (hG : Local ν G) (hw : N.ht w = 0) :
    ∃ (m : ℕ) (C : ℝ), ∀ j : ℤ, Moments (fun i => trace ν N.v w F G i j) m C := by
  obtain ⟨m,A,B,hA,hB,he⟩ := cut hν N hF hG
  refine ⟨m, (Diagonal.row ν N A A 0 + Diagonal.row ν N B B 0) / 2, fun j => ?_⟩
  have hA' : Side ν N (move (j • w) A) := side_move hA hν (by rw [map_zsmul,hw,smul_zero])
  obtain ⟨φ,hφ,hr⟩ := row_moments hν hA' hB
  rw [row_moved hν hw] at hφ
  refine ⟨φ,hφ,fun n => ?_⟩
  have h := row_translate hν hw A B n 0 j
  simp only [zero_smul, move_zero, sub_zero] at h
  simp only [hr,h,he]

private theorem trace_bounded (hν : IsReflectionPositiveState ν.toMeasure)
    (hF : Local ν F) (hG : Local ν G) (v w : Site) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i j : ℤ, |trace ν v w F G i j| ≤ D := by
  refine ⟨Real.sqrt (∫ σ, F σ ^ 2 ∂ν.toMeasure) * Real.sqrt (∫ σ, G σ ^ 2 ∂ν.toMeasure),
    by positivity, fun i j => ?_⟩
  let t := i • v + j • w
  have hi := (memLp_two_iff_integrable_sq hF.mem.aestronglyMeasurable).mp hF.mem
  have hg := (local_move hG hν t).mem
  have hj := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg
  have hb := OrderedPhase.Wick.abs_integral_mul_le_sqrt hi hj
  have he : (∫ σ, move t G σ ^ 2 ∂ν.toMeasure) = (∫ σ, G σ ^ 2 ∂ν.toMeasure) :=
    (shifted hν t).integral_comp' (fun σ => G σ ^ 2)
  rw [he] at hb
  exact hb

/-- The same decay constant works on every transverse translate.
The delays at the two ends need not agree. -/
theorem trace_decay (hν : IsReflectionPositiveState ν.toMeasure)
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
  refine ⟨E,hE,fun j => he _ (fun i => (hd i j).trans h₁) (Diagonal.delay (hA j) n h₂) ?_⟩
  simp only [trace_swap hν, Nat.add_comm m n]
  exact Diagonal.delay (hB j) m h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Trace
end
