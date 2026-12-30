module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Eventually bounded operators of the lattice planes have a limit on the
physical space, defined by the matrix elements of physical vectors. Transfer
steps on either side become physical heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Loop.Time.Light.Recover (pullback pullback_inner)
open Equator.Plane.Bridge (Config)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- The operators are bounded along the ultrafilter. -/
def Tame (U : Ultrafilter ℕ) (S : ℕ → Whole ν →L[ℂ] Whole ν) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in U, ‖S i‖ ≤ C

open scoped Classical in
/-- The bounded section that agrees with the sequence where it is at most C. -/
def clipped (S : ℕ → Whole ν →L[ℂ] Whole ν) (C : ℝ) : operators (family ν) :=
  ⟨fun i => if ‖S i‖ ≤ C then S i else 0,max C 0,fun i => by
    dsimp only
    split
    · exact le_max_of_le_left ‹_›
    · rw [norm_zero]
      exact le_max_right _ _⟩

theorem clipped_eq {S : ℕ → Whole ν →L[ℂ] Whole ν} {C : ℝ} (h : ∀ᶠ i in U, ‖S i‖ ≤ C) :
    ∀ᶠ i in U, (clipped S C).val i = S i := h.mono fun _ hi => ite_eq_left hi

open scoped Classical in
/-- The physical operator with the limits of the lattice matrix elements. -/
def physicalLimit (S : ℕ → Whole ν →L[ℂ] Whole ν) :
    Hilbert hν (nested_le U hW) ht →L[ℂ] Hilbert hν (nested_le U hW) ht :=
  if h : Tame U S then pullback (toWhole hν hW ht) (operator U (clipped S h.choose)) else 0

variable {S S' : ℕ → Whole ν →L[ℂ] Whole ν} {x y : Hilbert hν (nested_le U hW) ht}
    {ξ η : sections (family ν)}

theorem limit_inner (hS : Tame U S) (hx : vector U ξ = toWhole hν hW ht x)
    (hy : vector U η = toWhole hν hW ht y) :
    Tendsto (fun i => ⟪ξ.val i,S i (η.val i)⟫_ℂ) U (𝓝 ⟪x,physicalLimit hν hW ht S y⟫_ℂ) := by
  rw [physicalLimit,dite_eq_left hS,pullback_inner,← hx,← hy]
  refine (matrix_element U (clipped S hS.choose) ξ η).congr' ?_
  filter_upwards [clipped_eq hS.choose_spec] with i hi
  rw [hi]

/-- Two physical operators with the same limits of matrix elements agree. -/
theorem limit_unique (hS : Tame U S)
    {A : Hilbert hν (nested_le U hW) ht →L[ℂ] Hilbert hν (nested_le U hW) ht}
    (h : ∀ x y ξ η, vector U ξ = toWhole hν hW ht x → vector U η = toWhole hν hW ht y →
      Tendsto (fun i => ⟪ξ.val i,S i (η.val i)⟫_ℂ) U (𝓝 ⟪x,A y⟫_ℂ)) :
    physicalLimit hν hW ht S = A := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  obtain ⟨ξ,hξ⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
    (tendsto_nat_floor_atTop.comp ht) (toWhole hν hW ht x)
  obtain ⟨η,hη⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
    (tendsto_nat_floor_atTop.comp ht) (toWhole hν hW ht y)
  exact tendsto_nhds_unique (limit_inner hν hW ht hS hξ hη) (h x y ξ η hξ hη)

theorem limit_norm {C : ℝ} (hC : 0 ≤ C) (h : ∀ᶠ i in U, ‖S i‖ ≤ C) :
    ‖physicalLimit hν hW ht S‖ ≤ C := by
  have hS : Tame U S := ⟨C,h⟩
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => ?_
  rw [physicalLimit,dite_eq_left hS]
  have hb : ‖operator U (clipped S hS.choose)‖ ≤ C := norm_operator U hC (by
    filter_upwards [h,clipped_eq hS.choose_spec] with i hi he
    rwa [he])
  let J := (toWhole hν hW ht).toContinuousLinearMap
  have hJ : ‖J.adjoint‖ ≤ 1 := by
    rw [LinearIsometryEquiv.norm_map]
    exact (toWhole hν hW ht).norm_toContinuousLinearMap_le
  change ‖J.adjoint (operator U (clipped S hS.choose) (toWhole hν hW ht y))‖ ≤ _
  refine (J.adjoint.le_of_opNorm_le hJ _).trans ?_
  rw [one_mul]
  refine ((operator U (clipped S hS.choose)).le_of_opNorm_le hb _).trans_eq ?_
  rw [LinearIsometry.norm_map]

theorem limit_sub (hS : Tame U S) (hS' : Tame U S') :
    physicalLimit hν hW ht (fun i => S i - S' i) =
      physicalLimit hν hW ht S - physicalLimit hν hW ht S' := by
  have hd : Tame U fun i => S i - S' i := by
    obtain ⟨C,hC⟩ := hS
    obtain ⟨D,hD⟩ := hS'
    refine ⟨C+D,?_⟩
    filter_upwards [hC,hD] with i h₁ h₂
    exact (norm_sub_le (S i) (S' i)).trans (add_le_add h₁ h₂)
  refine limit_unique hν hW ht hd fun x y ξ η hx hy => ?_
  rw [sub_apply,inner_sub_right]
  refine ((limit_inner hν hW ht hS hx hy).sub (limit_inner hν hW ht hS' hx hy)).congr fun i => ?_
  rw [sub_apply,inner_sub_right]

/-- A vanishing change of the lattice operators does not change the limit. -/
theorem limit_congr (hS : Tame U S) (h : Tendsto (fun i => ‖S i - S' i‖) U (𝓝 0)) :
    physicalLimit hν hW ht S = physicalLimit hν hW ht S' := by
  have hS' : Tame U S' := by
    obtain ⟨C,hC⟩ := hS
    refine ⟨C+1,?_⟩
    filter_upwards [hC,h.eventually_le_const zero_lt_one] with i h₁ h₂
    have h₃ := norm_le_insert (S i) (S' i)
    linarith only [h₁,h₂,h₃]
  have hz : physicalLimit hν hW ht (fun i => S i - S' i) = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
    rw [zero_add]
    exact limit_norm hν hW ht hε.le (h.eventually_le_const hε)
  rw [limit_sub hν hW ht hS hS'] at hz
  exact sub_eq_zero.mp hz

theorem limit_adjoint (hS : Tame U S) :
    physicalLimit hν hW ht (fun i => (S i).adjoint) = (physicalLimit hν hW ht S).adjoint := by
  have hS' : Tame U fun i => (S i).adjoint := by
    obtain ⟨C,hC⟩ := hS
    exact ⟨C,hC.mono fun i hi => by rwa [LinearIsometryEquiv.norm_map]⟩
  refine limit_unique hν hW ht hS' fun x y ξ η hx hy => ?_
  have h := limit_inner hν hW ht hS hy hx
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm (𝕜 := ℂ) (physicalLimit hν hW ht S x) y]
  refine ((Complex.continuous_conj.tendsto _).comp h).congr fun i => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact inner_conj_symm (𝕜 := ℂ) (S i (ξ.val i)) (η.val i)

/-- Transfer steps before the operator become physical heat. -/
theorem limit_heat (hS : Tame U S) {s : ℝ} (hs : 0 < s) :
    physicalLimit hν hW ht (fun i => S i * step hν ^ count t s i) =
      physicalLimit hν hW ht S * time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) := by
  have hn (n : ℕ) : ‖step hν ^ n‖ ≤ 1 := Energy.contract_pow (step_norm hν) n
  have hS' : Tame U fun i => S i * step hν ^ count t s i := by
    obtain ⟨C,hC⟩ := hS
    exact ⟨C,hC.mono fun i hi => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hn _)).trans hi)⟩
  refine limit_unique hν hW ht hS' fun x y ξ η hx hy => ?_
  rw [mul_apply_eq_comp]
  refine limit_inner hν hW ht hS (η := act (wholePower (step hν) (step_norm hν) (count t s)) η) hx ?_
  rw [toWhole_heat hν hW ht hs,← hy,operator_vector]

/-- Transfer steps after the operator become physical heat. -/
theorem heat_limit (hS : Tame U S) {s : ℝ} (hs : 0 < s) :
    physicalLimit hν hW ht (fun i => step hν ^ count t s i * S i) =
      time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) * physicalLimit hν hW ht S := by
  have hn (n : ℕ) : ‖step hν ^ n‖ ≤ 1 := Energy.contract_pow (step_norm hν) n
  have hS' : Tame U fun i => step hν ^ count t s i * S i := by
    obtain ⟨C,hC⟩ := hS
    exact ⟨C,hC.mono fun i hi => (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hn _)).trans hi)⟩
  have hself (n : ℕ) : (step hν ^ n).adjoint = step hν ^ n := by
    rw [← ContinuousLinearMap.star_eq_adjoint,star_pow,
      (step_positive hν).isSelfAdjoint.star_eq]
  have hz : 0 ≤ ((s:ℂ)*Complex.I).im := by simpa using hs.le
  have hstar : (time hν (nested_le U hW) ht ((s:ℂ)*Complex.I)).adjoint =
      time hν (nested_le U hW) ht ((s:ℂ)*Complex.I) := by
    have h := time_star hν (nested_le U hW) ht hz
    rw [ContinuousLinearMap.star_eq_adjoint] at h
    rw [← h]
    congr 1
    simp
  refine limit_unique hν hW ht hS' fun x y ξ η hx hy => ?_
  rw [mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left,hstar]
  refine (limit_inner hν hW ht hS (ξ := act (wholePower (step hν) (step_norm hν) (count t s)) ξ)
    ?_ hy).congr fun i => ?_
  · rw [toWhole_heat hν hW ht hs,← hx,operator_vector]
  · change ⟪(step hν ^ count t s i) (ξ.val i),_⟫_ℂ = _
    rw [mul_apply_eq_comp,← ContinuousLinearMap.adjoint_inner_left (step hν ^ count t s i),hself]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert
end
