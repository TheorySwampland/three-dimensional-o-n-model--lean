module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Moderate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Products of field values are of polynomial growth. Their expectations
converge along lattice laws also when the tests move with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Motion Stage Tame Path)
open Equator.Rigid.Special.Axis.Divergence.Field (values Moderate measurable_values)
open scoped Topology OnePoint

variable {L : Type} [Fintype L] {h k : (L → ℝ) → ℝ}

theorem moderate_const (c : ℝ) : Moderate (fun _ : L → ℝ => c) :=
  ⟨continuous_const,|c|,0,abs_nonneg _,fun y => by simp⟩

theorem moderate_coord (l : L) : Moderate (fun y : L → ℝ => y l) := by
  refine ⟨continuous_apply l,1,1,zero_le_one,fun y => ?_⟩
  rw [one_mul,pow_one]
  exact (Finset.single_le_sum (fun i _ => abs_nonneg (y i)) (Finset.mem_univ l)).trans
    (le_add_of_nonneg_left zero_le_one)

private theorem base (y : L → ℝ) : 1 ≤ 1 + ∑ l, |y l| :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem moderate_mul (hh : Moderate h) (hk : Moderate k) : Moderate (fun y => h y * k y) := by
  obtain ⟨hc,C,d,hC,hb⟩ := hh
  obtain ⟨hc',D,e,hD,hb'⟩ := hk
  refine ⟨hc.mul hc',C*D,d+e,mul_nonneg hC hD,fun y => ?_⟩
  have := base y
  rw [abs_mul,pow_add]
  exact (mul_le_mul (hb y) (hb' y) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem moderate_sub (hh : Moderate h) (hk : Moderate k) : Moderate (fun y => h y - k y) := by
  obtain ⟨hc,C,d,hC,hb⟩ := hh
  obtain ⟨hc',D,e,hD,hb'⟩ := hk
  refine ⟨hc.sub hc',C+D,d+e,add_nonneg hC hD,fun y => ?_⟩
  have h₁ := base y
  rw [add_mul]
  refine (abs_sub _ _).trans (add_le_add ((hb y).trans ?_) ((hb' y).trans ?_))
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.le_add_right _ _)) hC
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ (Nat.le_add_left _ _)) hD

theorem moderate_prod {I : Type} (s : Finset I) {q : I → (L → ℝ) → ℝ} (hq : ∀ i ∈ s, Moderate (q i)) :
    Moderate (fun y => ∏ i ∈ s, q i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using moderate_const (L := L) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact moderate_mul (hq a (Finset.mem_insert_self ..))
      (ih fun i hi => hq i (Finset.mem_insert_of_mem hi))

variable {ν : Grid.Law} {μ : FieldLaw 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {e : ℕ → Spacing} (col : L → Fin 2) {g : ℕ → L → RealTest} {f : L → RealTest}

/-- Expectations with moving tests. -/
theorem moving (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (e j)) μ)
    (hg : ∀ l, Motion (fun j => g j l) (f l)) (hh : Moderate h) :
    Tendsto (fun j => ∫ σ, h (values col (g j) ((z (e j)).val • S (e j) σ)) ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, h (values col f ω) ∂μ.toMeasure)) := by
  have hj := Limit.joint (fun j => FirstZero.law_regular hν hS z (e j)) hl col hg
  obtain ⟨P,r,B,hP,hPq,hPp⟩ := hj.path
  have ht := hP.tendsto_integral (hh.tame id hP.tame)
  rw [hPq] at ht
  have hm : Measurable h := hh.1.measurable
  rw [show (∫ ω, h (values col f ω) ∂μ.toMeasure) = ∫ y, h y ∂(Limit.project μ col f).toMeasure from
    (Limit.integral_of_preserving (Limit.project_preserving μ col f) hm).symm]
  refine ht.congr' ?_
  filter_upwards [hPp] with j hj'
  have hs : MeasurePreserving (fun σ => (z (e j)).val • S (e j) σ) ν.toMeasure (law ν S z (e j)).toMeasure :=
    ⟨(lattice_scaled hS z _).1,rfl⟩
  rw [hj']
  exact Limit.integral_of_preserving ((Limit.project_preserving _ col (g j)).comp hs) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
