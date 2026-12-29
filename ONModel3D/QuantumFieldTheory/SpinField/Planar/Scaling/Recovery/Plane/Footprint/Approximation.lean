module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite.Atom
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Schedule

/-! The same realization gives a bounded original-lattice approximation
supported in shrinking positive-time neighborhoods of a patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Approximation

open Critical Filter MeasureTheory NonGaussian Scaling QFTInfra.Foundation
open Separation.Transfer (Square)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {K : Set ℂ}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}

/-- Use bounded positive-time cylinders at increasingly small widths on the original mesh. -/
theorem exists_sequence (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (r : Plane.Realization ρ ν.toMeasure μ π G (fun n => Strong.Mesh.field S z (a n)))
    (X : Lp ℝ 2 μ.toMeasure) (hx : AEStronglyMeasurable[patchGerm μ K] X μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |X ω| ≤ 1) :
    ∃ (d : ℕ → ℝ) (F : ℕ → Ω → ℝ), Tendsto d atTop (𝓝 0) ∧
      (∀ n, 0 < d n ∧ Measurable (F n) ∧ (∀ σ, |F n σ| ≤ 1) ∧
        DependsOn (F n) (location (a n) ⁻¹' positiveTube K (d n))) ∧
      Square ρ (fun n => F n ∘ π n) (⇑X ∘ G) := by
  let q (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hq (j : ℕ) : 0 < q j := by dsimp [q]; positivity
  have htq : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose Y hY hbY hXY using fun j =>
    positive_dense (Plane.stationary hν hS ha hl) X hx hb (hq j) (hq j)
  let row (j n : ℕ) : Ξ → ℝ := Y j ∘ Strong.Mesh.field S z (a n) ∘ π n
  have hr (j : ℕ) : Square ρ (row j) (Y j ∘ G) := r.square (hY j)
  obtain ⟨m,hm,hrow⟩ := Stress.Fixed.Shell.Visitor.diagonal fun j =>
    (hr j).limit.eventually_lt_const (hq j)
  let F (n : ℕ) : Ω → ℝ := Y (m n) ∘ Strong.Mesh.field S z (a n)
  refine ⟨q ∘ m,F,htq.comp hm,?_,?_⟩
  · intro n
    refine ⟨hq _,(hY _).continuous.measurable.comp (r.measurable n),fun σ => hbY _ _,?_⟩
    exact Strong.Magnetic.local_lattice hS z (a n) (hY (m n)).measurable
  have hX := (Lp.memLp X).comp_measurePreserving r.field
  refine ⟨hX,fun n => (hr (m n)).varying n,?_⟩
  have hlim : Tendsto (fun n => 6*q (m n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using (htq.comp hm).const_mul (6:ℝ)
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hlim
  filter_upwards [hrow] with n hn
  have hYp := (hY (m n)).memLp μ.toMeasure
  have hG := (hr (m n)).fixed
  have herror := Strong.Coupling.chain ((hr (m n)).varying n) hG hG hX
  simp only [Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0),
    integral_zero,add_zero] at herror
  rw [Strong.Extension.transport r.field hYp (Lp.memLp X)] at herror
  simp_rw [sub_sq_comm (Y (m n) _)] at herror
  change (∫ ξ, (row (m n) n ξ-X (G ξ))^2 ∂ρ) ≤ 6*q (m n)
  simp only [Function.comp_apply] at hn
  exact herror.trans (by linarith only [hn,hXY (m n)])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Approximation
end
