module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Singlet
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Extend

/-! Recover a radial trajectory by Riesz representation from bounds
on exterior matrix elements. Only one physical time is needed.
The pullback on exterior tests is the adjoint of the map taking
a radius-ten vector to that plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Selection.Threshold
open scoped InnerProductSpace

structure Chart (P : Fiber) (Ω : P.E) where
  pull : P.E →L[ℝ] P.E
  dense : DenseRange pull
  vacuum : pull Ω = Ω
  average : P.E →L[ℝ] P.E
  symmetry : ∀ x y, ⟪average x,y⟫_ℝ = ⟪x,average y⟫_ℝ
  fixed : ∀ x, average x = x ↔ x ∈ P.invariant
  commute : ∀ x, average (pull x) = pull (average x)
  positive : ∀ x : P.E, x ≠ 0 → 0 < ⟪x,P.heat x⟫_ℝ
  compact : IsCompactOperator P.heat

namespace Chart

variable {P : Fiber} {Ω η : P.E} {d : ℝ} (A : Chart P Ω)

def test : ℕ → P.E →L[ℝ] P.E
  | 0 => A.pull
  | k+1 => P.heat.comp (test k)

theorem nonneg (A : Chart P Ω) (x : P.E) : 0 ≤ ⟪x,P.heat x⟫_ℝ := by
  by_cases h : x = 0
  · rw [h,inner_zero_left]
  exact (A.positive x h).le

variable [CompleteSpace P.E]

theorem dense_heat (A : Chart P Ω) : DenseRange P.heat := by
  change Dense (P.heat.range : Set P.E)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,Submodule.topologicalClosure_eq_top_iff]
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  by_contra hn
  have he := hx (P.heat x) ⟨x,rfl⟩
  rw [real_inner_comm] at he
  exact (A.positive x hn).ne' he

theorem dense_test (k : ℕ) : DenseRange (A.test k) := by
  induction k with
  | zero => exact A.dense
  | succ k ih => exact A.dense_heat.comp ih P.heat.continuous

def Exterior (A : Chart P Ω) (d : ℝ) (η : P.E) : Prop :=
  ∃ B > (0:ℝ), ∀ k : ℕ, ∀ z : P.E,
    |⟪η,z⟫_ℝ| ≤ B * (Real.exp d)^k * ‖A.test k z‖

private theorem represent (k : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : P.E, |⟪η,z⟫_ℝ| ≤ C * ‖A.test k z‖) :
    ∃ x : P.E, ‖x‖ ≤ C ∧ ∀ z : P.E, ⟪x,A.test k z⟫_ℝ = ⟪η,z⟫_ℝ := by
  let f := (InnerProductSpace.toDual ℝ P.E η).toLinearMap
  let g := (A.test k).toLinearMap
  have hg : DenseRange g := A.dense_test k
  have hf (z) : ‖f z‖ ≤ C * ‖g z‖ := by rw [Real.norm_eq_abs]; exact h z
  let φ := f.extendOfNorm g
  let x := (InnerProductSpace.toDual ℝ P.E).symm φ
  have he (z : P.E) : ⟪x,z⟫_ℝ = φ z := InnerProductSpace.toDual_symm_apply
  refine ⟨x,?_,fun z => ?_⟩
  · have hb : ‖φ x‖ ≤ C * ‖x‖ := LinearMap.norm_extendOfNorm_apply_le hg C hf x
    rw [← he,real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),sq] at hb
    rcases (norm_nonneg x).eq_or_lt with hx | hx
    · exact hx.symm.trans_le hC
    exact le_of_mul_le_mul_right hb hx
  rw [he]
  exact LinearMap.extendOfNorm_eq hg ⟨C,hf⟩ z

variable {A}

theorem Exterior.history (h : A.Exterior d η) :
    ∃ x : ℕ → P.E, History P d x ∧ ∀ z : P.E, ⟪x 0,A.pull z⟫_ℝ = ⟪η,z⟫_ℝ := by
  obtain ⟨B,hB,h⟩ := h
  choose x hb hx using fun k => A.represent k (by positivity : 0 ≤ B * (Real.exp d)^k) (h k)
  refine ⟨x,⟨?_,B,hB,hb⟩,hx 0⟩
  intro k
  apply (A.dense_test k).eq_of_inner_left ℝ
  intro z
  calc
    _ = ⟪x (k+1),P.heat (A.test k z)⟫_ℝ := P.symmetric _ _
    _ = ⟪η,z⟫_ℝ := hx (k+1) z
    _ = _ := (hx k z).symm

theorem Exterior.radial (h : A.Exterior d η) (hg : Gap P Ω d)
    (hi : η ∈ P.invariant) (hc : ⟪η,Ω⟫_ℝ = 0) :
    ∃ x ∈ singlet P Ω d, ∀ z : P.E, ⟪x,A.pull z⟫_ℝ = ⟪η,z⟫_ℝ := by
  obtain ⟨x,hx,he⟩ := h.history
  have hl := hx.low A.compact A.nonneg
  refine ⟨x 0,⟨⟨⟨band_le_magnetic hg.charge hl,?_⟩,?_⟩,hl⟩,he⟩
  · apply (A.fixed _).mp
    apply A.dense.eq_of_inner_left ℝ
    intro z
    rw [A.symmetry,A.commute,he,he,← A.symmetry,(A.fixed η).mpr hi]
  · apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    simpa only [A.vacuum,hc] using he Ω

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
