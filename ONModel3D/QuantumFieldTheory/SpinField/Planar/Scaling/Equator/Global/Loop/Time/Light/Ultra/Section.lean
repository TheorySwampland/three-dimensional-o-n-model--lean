module

public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-! # Bounded sections for the Hilbert ultraproduct

The inner product is the scalar limit before quotienting by the null
space. The index may include both finite-volume cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra

open Filter Metric Set UniformSpace
open scoped Topology InnerProductSpace ComplexConjugate

variable {ι : Type*}

def sections (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] :
    Submodule ℂ (∀ i, E i) where
  carrier := {x | ∃ C : ℝ, ∀ i, ‖x i‖ ≤ C}
  zero_mem' := ⟨0,fun _ => norm_zero.le⟩
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨D,hD⟩
    exact ⟨C+D,fun i => (norm_add_le _ _).trans (add_le_add (hC i) (hD i))⟩
  smul_mem' := by
    rintro c x ⟨C,hC⟩
    exact ⟨‖c‖*C,fun i => (norm_smul c (x i)).trans_le
      (mul_le_mul_of_nonneg_left (hC i) (norm_nonneg c))⟩

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (U : Ultrafilter ι)

def pair (x y : sections E) : ℂ :=
  limUnder U (fun i => ⟪x.val i,y.val i⟫_ℂ)

theorem pair_limit (x y : sections E) :
    Tendsto (fun i => ⟪x.val i,y.val i⟫_ℂ) U (𝓝 (pair U x y)) := by
  obtain ⟨c,hc⟩ := x.property
  obtain ⟨d,hd⟩ := y.property
  have h : ∀ᶠ i in U, ⟪x.val i,y.val i⟫_ℂ ∈ closedBall (0:ℂ) (c*d) := by
    refine .of_forall fun i => ?_
    rw [mem_closedBall,dist_zero_right]
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hc i) (hd i) (norm_nonneg _) ((norm_nonneg _).trans (hc i)))
  obtain ⟨t,_,ht⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds'
    (U.map (fun i => ⟪x.val i,y.val i⟫_ℂ)) h
  exact tendsto_nhds_limUnder ⟨t,ht⟩

def Sheet (_U : Ultrafilter ι) (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] := ↥(sections E)

instance : AddCommGroup (Sheet U E) := inferInstanceAs (AddCommGroup (sections E))
instance : Module ℂ (Sheet U E) := inferInstanceAs (Module ℂ (sections E))

def pack : sections E ≃ₗ[ℂ] Sheet U E where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance core : PreInnerProductSpace.Core ℂ (Sheet U E) where
  inner x y := pair U ((pack U).symm x) ((pack U).symm y)
  conj_inner_symm x y := by
    let a := (pack U).symm x
    let b := (pack U).symm y
    exact tendsto_nhds_unique ((pair_limit U b a).star.congr fun i =>
      inner_conj_symm (𝕜 := ℂ) _ _) (pair_limit U a b)
  re_inner_nonneg x := by
    let a := (pack U).symm x
    apply ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (pair_limit U a a))
    exact .of_forall fun i => (sq_nonneg ‖a.val i‖).trans_eq
      (inner_self_eq_norm_sq (𝕜 := ℂ) (a.val i)).symm
  add_left x y z := by
    rw [map_add]
    apply tendsto_nhds_unique (pair_limit U _ _)
    refine ((pair_limit U _ _).add (pair_limit U _ _)).congr ?_
    exact fun i => (inner_add_left _ _ _).symm
  smul_left x y c := by
    rw [map_smul]
    apply tendsto_nhds_unique (pair_limit U _ _)
    refine ((pair_limit U _ _).const_mul _).congr ?_
    exact fun i => (inner_smul_left _ _ _).symm

instance : SeminormedAddCommGroup (Sheet U E) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (Sheet U E) := InnerProductSpace.ofCore (core U)

abbrev Space (U : Ultrafilter ι) (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] := Completion (Sheet U E)

def vector : sections E →ₗ[ℂ] Space U E :=
  (Completion.toComplL (S := ℂ)).toLinearMap.comp (pack U).toLinearMap

theorem dense_vector : DenseRange (vector U (E := E)) :=
  Completion.denseRange_coe.comp (pack U).surjective.denseRange (Completion.continuous_coe _)

theorem inner_vector (x y : sections E) :
    Tendsto (fun i => ⟪x.val i,y.val i⟫_ℂ) U (𝓝 ⟪vector U x,vector U y⟫_ℂ) := by
  rw [show ⟪vector U x,vector U y⟫_ℂ = pair U x y from
    Completion.inner_coe (pack U x) (pack U y)]
  exact pair_limit U x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Ultra
end
