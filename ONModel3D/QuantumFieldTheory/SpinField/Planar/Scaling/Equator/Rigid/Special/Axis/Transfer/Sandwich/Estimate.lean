module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Sandwich.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Sandwich
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Reading

/-! The norm of a physical heat sandwich is bounded by the joint absolute moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer

open Critical Filter MeasureTheory NonGaussian Recovery.Strong Margin.Sequence
open Recovery.Plane (Realization space stationary vacuum vacuum_ae)
open Recovery.Plane.Embedding (translation)
open Equator.Loop.Time
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Selection.Letter.Packet.Field.Annulus (move move_zero)
open scoped Topology BigOperators InnerProductSpace ComplexConjugate

private theorem word_replicate_end {μ : FieldLaw 2} (T : ℝ → space μ →L[ℂ] space μ)
    (B : Reading μ zeroRecord) (s : ℝ) (n : ℕ) (x : space μ) :
    Margin.Sequence.word T (List.replicate n (2*s,B) ++ [(s,Reading.one μ zeroRecord)]) x =
      ((T (2*s) * B.multiplier)^n) (T s x) := by
  induction n with
  | zero => simp [Margin.Sequence.word]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, Margin.Sequence.word, ih, pow_succ', mul_apply_eq_comp]
    rfl

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "T" => fun s : ℝ => translation hν hS ha hl (Pi.single 0 s)

include r hn hu hv ht he

theorem plane_sandwich_norm {s R : ℝ} (hs : 0 < s) (hR : 0 ≤ R) (B : Reading μ zeroRecord)
    (hbound : ∀ n : ℕ, (∫ ω, ∏ j ∈ Finset.range n,
      |B.value (move (Pi.single 0 (s + 2*s*(j:ℝ))) ω)| ∂μ.toMeasure) ≤ R^n) :
    ‖T s * B.multiplier * T s‖ ≤ R := by
  let p (n : ℕ) (ω : Field 2) := ∏ j ∈ Finset.range n, B.value (move (Pi.single 0 (s + 2*s*(j:ℝ))) ω)
  let v (n : ℕ) := move (Pi.single 0 (2*s*(n:ℝ)))
  have hv' (n : ℕ) : MeasurePreserving (v n) μ.toMeasure μ.toMeasure := stationary hν hS ha hl _
  have hrepeat (n : ℕ) (f : space μ) :
      Margin.Sequence.word T (sandwichSteps s B n) f = ((T s * B.multiplier * T s)^(n+1)) f := by
    rw [sandwichSteps, List.cons_append, Margin.Sequence.word, word_replicate_end, sandwich_pow_succ,
      pow_two, ← plane_heat_add r hν hS ha hl hn hu hv ht he hs hs, ← two_mul]
    rfl
  have hp (n : ℕ) : Integrable (fun ω => |p n ω|) μ.toMeasure := by
    cases n with
    | zero => simp [p]
    | succ n =>
      have hi := (integrable_expect hν hS ha hl (Reading.one μ zeroRecord)
        (sandwichSteps s B n) (vacuum μ) (vacuum μ)).norm
      refine hi.congr ?_
      filter_upwards [vacuum_ae μ, (hv' (n+1)).quasiMeasurePreserving.ae_eq_comp (vacuum_ae μ)] with ω h₁ h₂
      have hlast : (vacuum μ).val (move (Pi.single 0 (2*s*((n:ℝ)+1))) ω) = 1 := by
        simpa only [Function.comp_apply, v, Nat.cast_add, Nat.cast_one] using h₂
      have hone : (Reading.one μ zeroRecord).value ω = 1 := rfl
      simp only [value_sandwichSteps, hone, h₁, map_one, Complex.ofReal_one, mul_one, one_mul,
        hlast, ← Complex.ofReal_prod, Complex.norm_real, Real.norm_eq_abs, p]
  refine norm_le_of_sandwich_pairs (plane_heat_selfAdjoint r hν hS ha hl hn hu hv ht he hs) ?_ hR
    hv' hp (fun n => by simpa only [p, Finset.abs_prod] using hbound n) ?_
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, Reading.multiplier_adjoint]
  · intro n f
    cases n with
    | zero =>
      simp only [pow_zero, one_apply_eq_self, p, v, Finset.range_zero, Finset.prod_empty,
        Nat.cast_zero, mul_zero, Pi.single_zero, move_zero, Complex.ofReal_one, mul_one]
      change ⟪f.val,f.val⟫_ℂ = ∫ ω, conj (f.val ω) * f.val ω ∂μ.toMeasure
      rw [L2.inner_def]
      exact integral_congr_ae (.of_forall fun ω => by
        change ⟪f.val ω,f.val ω⟫_ℂ = conj (f.val ω) * f.val ω
        rw [RCLike.inner_apply, mul_comm])
    | succ n =>
      rw [← hrepeat, expect_sandwichSteps hν hS ha hl hn hs B]
      simp only [p, v, Complex.ofReal_prod, Nat.cast_add, Nat.cast_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer
end
