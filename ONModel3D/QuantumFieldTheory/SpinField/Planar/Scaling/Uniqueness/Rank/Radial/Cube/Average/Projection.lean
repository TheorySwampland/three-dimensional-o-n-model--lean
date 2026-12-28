module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

/-! The finite spatial average is the projection onto the magnetic
vectors fixed by all forty-eight isometries. It commutes with every
integer heat power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube

open Critical MeasureTheory Thermal
open NonGaussian (betaChi)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Crossing.Spectrum}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))
    (x : ↥(clusterLaws ν S p))

def fixed : Submodule ℝ (H d x) where
  carrier := {v | ∀ g, act hν hS hp d x g v = v}
  zero_mem' g := map_zero _
  add_mem' hu hv g := by rw [map_add, hu g, hv g]
  smul_mem' r v hv g := by rw [map_smul, hv g]

theorem mem_fixed {v : H d x} :
    v ∈ fixed hν hS hp d x ↔ ∀ g, act hν hS hp d x g v = v := Iff.rfl

theorem fixed_closed : IsClosed (fixed hν hS hp d x : Set (H d x)) := by
  have he : (fixed hν hS hp d x : Set (H d x)) = ⋂ g, {v | act hν hS hp d x g v = v} :=
    Set.ext fun v => by rw [Set.mem_iInter]; exact mem_fixed hν hS hp d x
  rw [he]
  exact isClosed_iInter fun g => isClosed_eq (act hν hS hp d x g).continuous continuous_id

def average : H d x →L[ℝ] H d x :=
  (48 : ℝ)⁻¹ • ∑ g : Element, (act hν hS hp d x g).toContinuousLinearEquiv.toContinuousLinearMap

theorem average_apply (v : H d x) :
    average hν hS hp d x v = (48 : ℝ)⁻¹ • ∑ g, act hν hS hp d x g v := by
  rw [average, smul_apply, sum_apply]
  rfl

theorem average_mem (v : H d x) : average hν hS hp d x v ∈ fixed hν hS hp d x := by
  intro g
  rw [average_apply, map_smul, map_sum]
  simp only [← act_mul]
  exact congrArg ((48 : ℝ)⁻¹ • ·) (Equiv.sum_comp (Equiv.mulLeft g) fun k => act hν hS hp d x k v)

theorem average_fixed {v : H d x} (hv : v ∈ fixed hν hS hp d x) :
    average hν hS hp d x v = v := by
  rw [average_apply]
  simp only [(mem_fixed hν hS hp d x).mp hv, Finset.sum_const, Finset.card_univ, card,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem inner_average (v : H d x) {w : H d x} (hw : w ∈ fixed hν hS hp d x) :
    ⟪average hν hS hp d x v,w⟫_ℝ = ⟪v,w⟫_ℝ := by
  have he (g : Element) : ⟪act hν hS hp d x g v,w⟫_ℝ = ⟪v,w⟫_ℝ := by
    have h := (act hν hS hp d x g).inner_map_map v w
    rwa [(mem_fixed hν hS hp d x).mp hw g] at h
  rw [average_apply, real_inner_smul_left, sum_inner]
  simp only [he, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
  push_cast
  ring

theorem average_step (v : H d x) :
    average hν hS hp d x (step d x v) = step d x (average hν hS hp d x v) := by
  simp only [average_apply, act_step, map_smul, map_sum]

theorem average_power (n : ℕ) (v : H d x) :
    average hν hS hp d x ((step d x ^ n) v) = (step d x ^ n) (average hν hS hp d x v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, average_step, ih, mul_apply_eq_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Cube
end
